# Sliding-Window Barriers and Kernel-Checked Exact Integer Delsarte Certificates for Sidon Sets in Lean 4

[![GitHub Pages](https://img.shields.io/badge/GitHub%20Pages-Live%20Summary-38bdf8?style=flat-square&logo=github)](https://jrobert1430-cyber.github.io/erdos30-delsarte-barriers-lean/)
[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0-4ade80?style=flat-square)](lean-toolchain)
[![Axioms](https://img.shields.io/badge/Axioms-Standard%20Only-a78bfa?style=flat-square)](receipts/final_audit.txt)
[![License](https://img.shields.io/badge/License-Apache--2.0%20%2F%20CC--BY--4.0-slate?style=flat-square)](LICENSE)

**Author:** Josh Roberts

> [!IMPORTANT]
> **Plain-English Bottom Line & Scope Notice:** Erdős Problem #30 ($h(N) \le \sqrt{N} + O_\varepsilon(N^\varepsilon)$) remains **open**; this repository does **not** prove `Erdos30Conjecture`. Instead, we prove inside Lean 4.36.0's kernel that the classical uniform sliding-window argument (`window_ineq`) cannot exclude $k = \sqrt{N} + N^{1/4}$ at any fourth power $N = u^4$ ($u \ge 2$), and we break past that barrier at finite $N \le 81$ using a purely integral rational-rotation Delsarte LP verifier (`Erdos30/Delsarte.lean`, zero `native_decide`), formally certifying $h(16) = 5 < 6$ and $h(81) = 11 < 12$. Classical Sidon set infrastructure in Lean 4 (including Singer's construction and Lindström bounds) was independently formalized by Hulak, Ramos, and de Queiroz (`arXiv:2605.03274`, May 2026).

![Overview of Sliding-Window Barriers and Kernel-Checked Delsarte Certificates](figures/overview.svg)

## Distinct Contributions

1. **Machine-checked sliding-window barrier (`window_barrier`):** Along every fourth power $N = u^4$ ($u \ge 2$), $k = u^2 + u = \sqrt{N} + N^{1/4}$ satisfies $k^2 m \le (N + m - 1)(k + m - 1)$ for **every** window length $m \ge 1$ (`Erdos30/Frontier.lean`), bracketing the uniform-window method's optimal additive constant in $[0, 1/2]$.
2. **Purely integral rational-rotation Delsarte verifier (`Erdos30/Delsarte.lean`):** Replaces floating-point cosines $\cos(d\theta_j)$ with exact integer Toeplitz kernels $T_j(d) = r_j^{2N-d}\operatorname{Re}((p_j + i q_j)^d)$ at Pythagorean triples $p_j^2 + q_j^2 = r_j^2$, paired with an $O(|C|\cdot N)$ pure-`List` evaluator (`certRHSFast`) checked via `decide` (zero `native_decide`).
3. **9 kernel-checked exact integer Delsarte certificates up to $N = 81$ (`Erdos30/DelsarteCerts.lean`):** Certifies exact `maxSidonSize N = k - 1` strictly below the sliding-window bound $W(N)$ at $N \in \{16, 17, 24, 30, 32, 42, 50, 54, 67, 81\}$ (`h(16)=h(17)=5`, `h(24)=6`, `h(30)=h(32)=7`, `h(42)=8`, `h(50)=h(54)=9`, `h(67)=10`, `h(81)=11`), formally breaking `window_barrier` at $N = 2^4 = 16$ and $N = 3^4 = 81$.

## Verified Lean 4.36.0 Summary

Reproduced deterministically by `python3 verify/verify_receipt.py` (or `--read-only`) and `./scripts/audit_axioms.sh`:

- **Lean 4.36.0 Formalization:** `1,835` LOC across `10` modules (`Erdos30.lean` + `Statement`, `Basic`, `SmallCases`, `Lindstrom`, `Constructions`, `Ruzsa`, `Frontier`, `Delsarte`, `DelsarteCerts`).
- **Kernel & Axiom Audit:** `117 / 117` audited declarations (and `30 / 30` headline theorems in `scripts/AxCheck.lean`) pass with **0 errors**, **0 `sorry`**, **0 `native_decide`**, and strictly standard axioms `[propext, Classical.choice, Quot.sound]`.
- **9 Kernel-Checked Exact Integer Delsarte Certificates (`3.2 s` total kernel build time):** Certifies exact `maxSidonSize N = k - 1` strictly below the sliding-window bound $W(N)$ at:
  `N ∈ {16, 17, 24, 30, 32, 42, 50, 54, 67, 81}` (`h(16)=h(17)=5`, `h(24)=6`, `h(30)=h(32)=7`, `h(42)=8`, `h(50)=h(54)=9`, `h(67)=10`, `h(81)=11`).
- **Formal Barrier Separations:** `Erdos30.window_barrier_beaten_16` ($N = 2^4 = 16$, $h(16) = 5 < 6$) and `Erdos30.window_barrier_beaten_81` ($N = 3^4 = 81$, $h(81) = 11 < 12$).

## Certified Values & Barrier Separations (`Erdos30/DelsarteCerts.lean`)

| $N$ | Window $W(N)$ | Certified $h(N)$ | Triples $J$ | $\|\tau\|$ digits | Pythagorean Triples $(p_j, q_j, r_j)$ | Optimal Sidon Witness |
|---:|---:|---:|---:|---:|---|---|
| **16** ($2^4$) | 6 | **5** | — | — | Monotonicity from $N = 17$ | `{1, 2, 5, 10, 12}` |
| 17 | 6 | 5 | 1 | 54 | `(24, 7, 25)` | `{1, 2, 5, 10, 12}` |
| 24 | 7 | 6 | 1 | 171 | `(2640, 511, 2689)` | `{1, 2, 5, 11, 13, 18}` |
| 30 | 8 | 7 | 1 | 122 | `(84, 13, 85)` | `{1, 2, 5, 11, 19, 24, 26}` |
| 32 | 8 | 7 | 1 | 153 | `(195, 28, 197)` | `{1, 2, 5, 11, 19, 24, 26}` |
| 42 | 9 | 8 | 1 | 217 | `(323, 36, 325)` | `{1, 2, 5, 10, 16, 23, 33, 35}` |
| 50 | 10 | 9 | 2 | 483 | `(264, 23, 265)`, `(220, 21, 221)` | `{1, 2, 6, 13, 26, 28, 36, 42, 45}` |
| 54 | 10 | 9 | 3 | 922 | `(176, 57, 185)`, `(7161, 1360, 7289)`, `(8265, 728, 8297)` | `{1, 2, 6, 13, 26, 28, 36, 42, 45}` |
| 67 | 11 | 10 | 3 | 1,441 | `(1591, 240, 1609)`, `(3440, 249, 3449)`, `(8881, 2280, 9169)` | `{1, 2, 7, 11, 24, 27, 35, 42, 54, 56}` |
| **81** ($3^4$) | 12 | **11** | 3 | 1,650 | `(416, 87, 425)`, `(3268, 405, 3293)`, `(9991, 600, 10009)` | `{1, 2, 5, 14, 29, 34, 48, 55, 65, 71, 73}` |

## Repository Map

| Path | Role |
|---|---|
| [`Erdos30/Statement.lean`](Erdos30/Statement.lean) | Immutable anchor specification (`IsSidon`, `IsSidonIn`, `maxSidonSize`, `Erdos30Conjecture`) |
| [`Erdos30/Basic.lean`](Erdos30/Basic.lean) | Maximum attainment (`exists_isSidonIn_card_eq_max`), monotonicity, and counting bound $k(k-1) \le 2(N-1)$ |
| [`Erdos30/SmallCases.lean`](Erdos30/SmallCases.lean) | Exact small values `maxSidonSize_{one..twelve}` ($N \in \{1,2,3,4,6,7,11,12\}$) |
| [`Erdos30/Lindstrom.lean`](Erdos30/Lindstrom.lean) | `window_ineq`, Lindström $+1$ bound, and sharpened $+1/2$ bound (Cilleruelo constant) |
| [`Erdos30/Constructions.lean`](Erdos30/Constructions.lean) | Erdős–Turán modular parabola lower bound ($p \le h(2p^2)$) |
| [`Erdos30/Ruzsa.lean`](Erdos30/Ruzsa.lean) | Ruzsa construction ($p-1 \le h(p(p-1))$) and Bertrand lower bound ($\lfloor\sqrt{N}\rfloor/2 \le h(N)$) |
| [`Erdos30/Frontier.lean`](Erdos30/Frontier.lean) | `two_sided_on_ruzsa_sequence`, `window_barrier`, `window_barrier_int`, `barrier_value_eq` |
| [`Erdos30/Delsarte.lean`](Erdos30/Delsarte.lean) | Integer Pythagorean Delsarte kernels (`pyT_pd`, `certG_pd`, `delsarte_sidon_ineq`, `certRHSFast_eq`) |
| [`Erdos30/DelsarteCerts.lean`](Erdos30/DelsarteCerts.lean) | All 9 kernel-checked Delsarte certificates ($N = 17..81$), 10 exact equalities, and barrier separations |
| [`REPORT.md`](REPORT.md) / [`paper/main.pdf`](paper/main.pdf) | Technical report, locked spec ([`SPEC_LOCKED.md`](SPEC_LOCKED.md)), and manuscript |
| [`verify/`](verify/) & [`receipts/`](receipts/) | Deterministic Python + Lean re-verifier (`verify_receipt.py`) and signed audit logs |

## Quickstart

```bash
# Build all Lean 4.36 modules and kernel-verify all 9 Delsarte certificates
lake build

# Run full build + comment-stripped forbidden-token scan + #print axioms on all 117 declarations
./scripts/audit_axioms.sh

# Run standalone headline #print axioms check
lake env lean scripts/AxCheck.lean

# Re-verify all 9 integer certificates in Python + Lean audit (non-destructive)
python3 verify/verify_receipt.py --read-only
```

## Assumptions, Verification & How to Challenge / Reproduce

- **Locked target definitions (`Erdos30/Statement.lean`):** Every theorem targets the fixed definitions `IsSidon`, `IsSidonIn`, and `maxSidonSize`. Any audit should inspect `Erdos30/Statement.lean` first to verify the definitions match the classical Sidon problem on $\{1,\dots,N\}$.
- **Kernel-only trust base (zero `native_decide`):** `./scripts/audit_axioms.sh` strips comments/strings via `scripts/strip_lean_comments.py` and rejects any occurrence of `sorry`, `admit`, `axiom`, `unsafe`, `partial`, `implemented_by`, `native_decide`, `extern`, or `opaque`, then checks `#print axioms` on all `117` audited declarations (allowing only `propext`, `Classical.choice`, `Quot.sound`).
- **Independent Python re-verification:** `python3 verify/verify_receipt.py --read-only` independently parses `data/cert_N*_k*.txt`, checks $p^2 + q^2 = r^2$, recomputes $G(d)$ and the exact integer Delsarte RHS in arbitrary-precision Python integers, checks every Golomb witness for distinct pairwise sums, confirms $W(N) = k$ via the quadratic discriminant, and executes both `audit_axioms.sh` and `lake env lean scripts/AxCheck.lean`.
- **Unchecked boundaries & limitations:**
  - Exact integer Delsarte certificates break `window_ineq` at finite $N \le 81$ ($N = 16, 81$), but do not asymptotically improve $O(N^{1/4})$ or resolve `Erdos30Conjecture` ($h(N) \le \sqrt{N} + O_\varepsilon(N^\varepsilon)$).
  - Singer's construction ($h(q^2+q+1) \ge q+1$) and 2023–2026 smoothed upper bounds (Balogh–Füredi–Roy `0.998`, Carter–O'Bryant–Tao `0.945`) are cited for context and not formalized in this repository.
  - Exhaustive C/Python computational tables (`scripts/sidon_explorer.c` for $N \le 90$, `scripts/window_constant_scan.py` reaching $0.4894$ at $N = 1{,}867{,}442$) are computational artifacts outside the Lean kernel.
- **How to falsify:** A claim in this repo would be invalidated if `Erdos30/Statement.lean` diverged from the standard definition of Sidon sets, if `./scripts/audit_axioms.sh` or `lake env lean scripts/AxCheck.lean` reported any non-standard axiom or forbidden token, or if `python3 verify/verify_receipt.py --read-only` failed to verify any of the 9 integer certificates against `data/cert_N*_k*.txt`.

## AI-Assistance and Reproducible Verification Disclosure

Portions of the Lean 4 proof engineering, certificate generation scripts, and manuscript drafting were assisted by custom locally trained reasoning models and an automated verification harness developed by the author, alongside general-purpose large language model assistants (Gemini and Claude). Every theorem, axiom check, exact integer Delsarte certificate ($N = 17..81$), and window-barrier separation is deterministically verified by Lean 4.36.0 (`lake build`, `scripts/audit_axioms.sh`, `scripts/AxCheck.lean`) and `verify/verify_receipt.py`; none of these models or tools are required to verify any result in this repository.

## License

Dual-licensed: Lean 4 formalization, scripts, certificate data, and verification artifacts under **Apache-2.0**; manuscript (`paper/`) and documentation under **CC-BY-4.0**. See [`LICENSE`](LICENSE).
