# Sliding-Window Barriers and Kernel-Checked Exact Integer Delsarte Certificates for Sidon Sets in Lean 4

**Author:** Josh Roberts

> **Scope Notice:** Erdős Problem #30 ($h(N) \le \sqrt{N} + O_\varepsilon(N^\varepsilon)$) remains **open**; this repository does **not** prove `Erdos30Conjecture`. Classical Sidon set infrastructure in Lean 4 (including Singer's construction and Lindström bounds) was independently formalized by Hulak, Ramos, and de Queiroz (`arXiv:2605.03274`, May 2026). Our distinct contributions are (1) the machine-checked sliding-window barrier (`window_barrier`) on $N = u^4$, (2) a purely integral rational-rotation Delsarte certificate verifier (`Erdos30/Delsarte.lean`, zero `native_decide`), and (3) all 9 kernel-checked exact integer Delsarte certificates up to $N = 81$ (`Erdos30/DelsarteCerts.lean`), formally breaking the sliding-window barrier at $N = 2^4 = 16$ and $N = 3^4 = 81$ inside Lean 4.36's kernel.

## Verified Lean 4.36.0 Summary

Reproduced deterministically by `python3 verify/verify_receipt.py` (or `--read-only`) and `./scripts/audit_axioms.sh`:

- **Lean 4.36.0 Formalization:** `1,835` LOC across `10` modules (`Erdos30.lean` + `Statement`, `Basic`, `SmallCases`, `Lindstrom`, `Constructions`, `Ruzsa`, `Frontier`, `Delsarte`, `DelsarteCerts`).
- **Kernel & Axiom Audit:** `117 / 117` audited declarations (and `30 / 30` headline theorems in `scripts/AxCheck.lean`) pass with **0 errors**, **0 `sorry`**, **0 `native_decide`**, and strictly standard axioms `[propext, Classical.choice, Quot.sound]`.
- **9 Kernel-Checked Exact Integer Delsarte Certificates (`3.2 s` total kernel build time):** Certifies exact `maxSidonSize N = k - 1` strictly below the sliding-window bound $W(N)$ at:
  `N ∈ {16, 17, 24, 30, 32, 42, 50, 54, 67, 81}` (`h(16)=h(17)=5`, `h(24)=6`, `h(30)=h(32)=7`, `h(42)=8`, `h(50)=h(54)=9`, `h(67)=10`, `h(81)=11`).
- **Formal Barrier Separations:** `Erdos30.window_barrier_beaten_16` ($N = 2^4 = 16$, $h(16) = 5 < 6$) and `Erdos30.window_barrier_beaten_81` ($N = 3^4 = 81$, $h(81) = 11 < 12$).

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

## AI-Assistance and Reproducible Verification Disclosure

Portions of the Lean 4 proof engineering, certificate generation scripts, and manuscript drafting were assisted by custom locally trained reasoning models and an automated verification harness developed by the author, alongside general-purpose large language model assistants (Gemini and Claude). Every theorem, axiom check, exact integer Delsarte certificate ($N = 17..81$), and window-barrier separation is deterministically verified by Lean 4.36.0 (`lake build`, `scripts/audit_axioms.sh`, `scripts/AxCheck.lean`) and `verify/verify_receipt.py`; none of these models or tools are required to verify any result in this repository.

## License

Dual-licensed: Lean 4 formalization, scripts, certificate data, and verification artifacts under **Apache-2.0**; manuscript (`paper/`) and documentation under **CC-BY-4.0**. See [`LICENSE`](LICENSE).
