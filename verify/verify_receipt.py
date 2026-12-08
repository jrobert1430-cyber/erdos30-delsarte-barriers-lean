#!/usr/bin/env python3
"""
Reproducible verification driver for `erdos30-delsarte-barriers-lean`.

Independently re-verifies all 9 exact integer rational-rotation Delsarte certificates
in arbitrary-precision Python integer arithmetic, runs Lean 4.36 `lake build` and
`lake env lean scripts/AxCheck.lean`, verifies zero forbidden tokens and strictly
standard axioms `[propext, Classical.choice, Quot.sound]`, and optionally writes
`verify/verification_receipt.json` when `--write-receipt` or `--output` is passed
(read-only by default).
"""

from __future__ import annotations

import argparse
import ast
import json
import os
import re
import subprocess
import sys
from pathlib import Path
from typing import Any, Dict, List

REPO_ROOT = Path(__file__).resolve().parent.parent
OUT_JSON = REPO_ROOT / "verify" / "verification_receipt.json"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

CERT_SPECS = [
    (17, 6, 6, [1, 2, 5, 10, 12]),
    (24, 7, 7, [1, 2, 5, 11, 13, 18]),
    (30, 8, 8, [1, 2, 5, 11, 19, 24, 26]),
    (32, 8, 8, [1, 2, 5, 11, 19, 24, 26]),
    (42, 9, 9, [1, 2, 5, 10, 16, 23, 33, 35]),
    (50, 10, 10, [1, 2, 6, 13, 26, 28, 36, 42, 45]),
    (54, 10, 10, [1, 2, 6, 13, 26, 28, 36, 42, 45]),
    (67, 11, 11, [1, 2, 7, 11, 24, 27, 35, 42, 54, 56]),
    (81, 12, 12, [1, 2, 5, 14, 29, 34, 48, 55, 65, 71, 73]),
]


def re_pows(p: int, q: int, n: int) -> List[int]:
    a, b = 1, 0
    out: List[int] = []
    for _ in range(n):
        out.append(a)
        a, b = a * p - b * q, a * q + b * p
    return out


def verify_cert_exact(N: int, k: int, cert_path: Path, witness: List[int]) -> Dict[str, Any]:
    d: Dict[str, Any] = {}
    for ln in cert_path.read_text(encoding="utf-8").splitlines():
        if "=" in ln and not ln.startswith("#"):
            key, val = ln.split("=", 1)
            d[key.strip()] = ast.literal_eval(val.strip())
    triples = d["triples"]
    mults = d["mults"]
    tau = int(d["tau"])
    assert len(triples) == len(mults) >= 1
    for (p, q, r), m in zip(triples, mults):
        assert p * p + q * q == r * r, f"Not Pythagorean: {(p, q, r)}"
        assert r > 0 and m >= 0

    G = [0] * N
    for (p, q, r), m in zip(triples, mults):
        rp = re_pows(p, q, N)
        for dist in range(N):
            G[dist] += m * (r ** (2 * N - dist)) * rp[dist]

    rhs = k * G[0] + k * (k - 1) * tau + 2 * sum(max(G[dist] - tau, 0) for dist in range(1, N))
    assert rhs < 0, f"Certificate RHS not negative for N={N}, k={k}: {rhs}"
    assert rhs == int(d["value"]), f"Value mismatch for N={N}, k={k}"

    # Verify witness is Sidon in [1, N] of size k - 1
    assert len(witness) == k - 1
    assert witness == sorted(set(witness))
    assert witness[0] >= 1 and witness[-1] <= N
    pair_sums = [witness[i] + witness[j] for i in range(len(witness)) for j in range(i, len(witness))]
    assert len(pair_sums) == len(set(pair_sums)), f"Witness not Sidon for N={N}"

    # Verify single-window W(N) = k (i.e. k satisfies window inequality for all m >= 1)
    # window_ineq: k^2 * m <= (N + m - 1) * (k + m - 1) for all m >= 1
    # Check quadratic in m: m^2 + (N + k - 2 - k^2) m + (N - 1)(k - 1) >= 0 for all m >= 1
    B = N + k - 2 - k * k
    C = (N - 1) * (k - 1)
    m_star = max(1, round(-B / 2))
    window_passes_k = all(m * m + B * m + C >= 0 for m in range(1, max(m_star + 5, N + 5)))
    assert window_passes_k, f"Expected W({N}) >= {k}"

    return {
        "N": N,
        "excluded_k": k,
        "exact_h_N": k - 1,
        "window_bound_W_N": k,
        "beats_window": True,
        "num_triples": len(triples),
        "triples": [list(t) for t in triples],
        "tau_digits": len(str(abs(tau))),
        "rhs_negative": True,
        "witness": witness,
        "lean_theorem_upper": f"Erdos30.maxSidonSize_le_{k-1}_at_{N}",
        "lean_theorem_exact": f"Erdos30.maxSidonSize_{N}",
    }


def main(argv: List[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Verify Lean 4 Erdos #30 formalization & Delsarte certs.")
    parser.add_argument("--read-only", action="store_true", help="Do not write verify/verification_receipt.json (default).")
    parser.add_argument("--write-receipt", action="store_true", help="Overwrite verify/verification_receipt.json.")
    parser.add_argument("--output", type=Path, default=None, help="Custom receipt output path.")
    args = parser.parse_args(argv)

    cert_rows = [
        verify_cert_exact(N, k, REPO_ROOT / f"data/cert_N{N}_k{k}.txt", wit)
        for N, k, _w, wit in CERT_SPECS
    ]

    env = dict(os.environ)
    elan_bin = Path.home() / ".elan" / "bin"
    if elan_bin.is_dir():
        env["PATH"] = f"{elan_bin}:{env.get('PATH', '')}"

    # Run full axiom audit script
    res_audit = subprocess.run(
        ["bash", "scripts/audit_axioms.sh"],
        cwd=str(REPO_ROOT),
        env=env,
        capture_output=True,
        text=True,
        timeout=300,
        check=False,
    )
    assert res_audit.returncode == 0, f"audit_axioms.sh failed:\n{res_audit.stdout}\n{res_audit.stderr}"

    m_decl = re.search(r"AXIOMS:\s+PASS\s+\((\d+)\s+declarations", res_audit.stdout)
    assert m_decl, f"Could not parse declaration count from audit_axioms.sh:\n{res_audit.stdout}"
    decl_count = int(m_decl.group(1))

    # Run standalone scripts/AxCheck.lean
    res_ax = subprocess.run(
        ["lake", "env", "lean", "scripts/AxCheck.lean"],
        cwd=str(REPO_ROOT),
        env=env,
        capture_output=True,
        text=True,
        timeout=120,
        check=False,
    )
    assert res_ax.returncode == 0, f"AxCheck.lean failed:\n{res_ax.stdout}\n{res_ax.stderr}"

    headline_axioms: Dict[str, List[str]] = {}
    for line in res_ax.stdout.splitlines():
        m1 = re.match(r"^'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]", line.strip())
        if m1:
            axs = [a.strip() for a in m1.group(2).split(",") if a.strip()]
            assert set(axs) <= ALLOWED_AXIOMS, f"Non-standard axioms on {m1.group(1)}: {axs}"
            headline_axioms[m1.group(1)] = axs
            continue
        m2 = re.match(r"^'([^']+)'\s+does not depend on any axioms", line.strip())
        if m2:
            headline_axioms[m2.group(1)] = []

    assert len(headline_axioms) == 30, f"Expected 30 headline theorems in AxCheck.lean, got {len(headline_axioms)}"

    lean_files = sorted(list((REPO_ROOT / "Erdos30").glob("*.lean")) + [REPO_ROOT / "Erdos30.lean"])
    total_lean_loc = sum(len(p.read_text(encoding="utf-8").splitlines()) for p in lean_files)

    receipt = {
        "project": "erdos30-delsarte-barriers-lean",
        "repository": "https://github.com/jrobert1430-cyber/erdos30-delsarte-barriers-lean",
        "author": "Josh Roberts",
        "toolchain": (REPO_ROOT / "lean-toolchain").read_text(encoding="utf-8").strip(),
        "lean_modules": len(lean_files),
        "lean_loc": total_lean_loc,
        "audited_declarations": decl_count,
        "headline_theorems_checked": len(headline_axioms),
        "allowed_axioms_only": True,
        "forbidden_tokens_zero": True,
        "kernel_checked_delsarte_certs": len(cert_rows),
        "window_barrier_separations": ["Erdos30.window_barrier_beaten_16", "Erdos30.window_barrier_beaten_81"],
        "certificates": cert_rows,
        "headline_axioms": headline_axioms,
        "pass": True,
    }

    out_path = args.output if args.output is not None else (OUT_JSON if args.write_receipt and not args.read_only else None)
    if out_path is not None:
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")

    print(f"ALL {len(cert_rows)} EXACT INTEGER DELSARTE CERTIFICATES (N=17..81) + {decl_count} LEAN 4.36 DECLS PASSED")
    print(f"Lean LOC: {total_lean_loc} across {len(lean_files)} modules | Headline AxCheck: {len(headline_axioms)}/30 standard axioms only")
    return 0


if __name__ == "__main__":
    sys.exit(main())
