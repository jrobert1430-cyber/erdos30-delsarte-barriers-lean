---
title: "Erdős #30 (Sidon sets) — Research & Lean 4 Formalization Report"
date: 2026-11-28
type: report
tags: [erdos30, sidon, lean4, report]
---

# Erdős Problem #30 — Report

> [!IMPORTANT]
> Erdős #30 (`h(N) ≤ √N + O_ε(N^ε)`) is **still open**. This repository does **not** prove
> `Erdos30Conjecture`. It contains kernel-checked classical bounds, two lower-bound
> constructions, and a machine-checked proof that the second-moment (sliding-window) method
> cannot get below `√N + N^{1/4}`.

## Headline results (all compile under `lake build`; `#print axioms` = `propext`, `Classical.choice`, `Quot.sound`)

| Result | Lean name | File |
|---|---|---|
| `h(N)` is attained by a witness (the `sSup` is a real maximum) | `exists_isSidonIn_card_eq_max` | [Basic.lean](Erdos30/Basic.lean) |
| `k(k−1) ≤ 2(N−1)` | `card_mul_card_sub_one_le` | Basic.lean |
| Exact `h(1..4,6,7,11,12) = 1,2,2,3,3,4,4,5` | `maxSidonSize_{one,…,twelve}` | [SmallCases.lean](Erdos30/SmallCases.lean) |
| `k²m ≤ (N+m−1)(k+m−1)` for every window length `m ≥ 1` | `window_ineq` | [Lindstrom.lean](Erdos30/Lindstrom.lean) |
| `h(N) ≤ √N + N^{1/4} + 1` (Erdős–Turán / Lindström) | `maxSidonSize_le_lindstrom` | Lindstrom.lean |
| `h(N) ≤ √N + N^{1/4} + 1/2` (same constant as Cilleruelo) | `maxSidonSize_le_sqrt_add_rpow_add_half` | Lindstrom.lean |
| `p ≤ h(2p²)` for every prime `p` (Erdős–Turán parabola) | `prime_le_maxSidonSize` | [Constructions.lean](Erdos30/Constructions.lean) |
| `p − 1 ≤ h(p(p−1))` for every prime `p` (Ruzsa) | `prime_sub_one_le_maxSidonSize` | [Ruzsa.lean](Erdos30/Ruzsa.lean) |
| `⌊√N⌋/2 ≤ h(N)` for every `N` (Ruzsa + Bertrand) | `sqrt_div_two_le_maxSidonSize` | Ruzsa.lean |
| `√N − ½ ≤ h(N) ≤ √N + N^{1/4} + ½` on `N = p(p−1)` | `two_sided_on_ruzsa_sequence` | [Frontier.lean](Erdos30/Frontier.lean) |
| **Barrier:** for `N = u⁴`, `u ≥ 2`, `k = u²+u` satisfies the window inequality for **every** `m` | `window_barrier` | Frontier.lean |

## Layer A — Intuition

A Sidon set has all pairwise sums distinct. Equivalently, all pairwise differences are distinct.
In `[1,N]` there are only `N−1` possible positive differences, which gives the easy bound
`h(N) ≲ √(2N)`. The truth is `√N`: the Erdős–Turán, Ruzsa and Singer constructions reach
`√N − O(1)` infinitely often.

**Upper bound engine (window argument).** Slide a window of length `m` across `[1, N+m−1]` and
let `c_s` be the number of points of `A` in the window ending at `s`.
- Each point lies in exactly `m` windows, so `Σ c_s = km`.
- Pairs of points in the same window are counted by `Σ c_s²`. Each nonzero difference occurs
  at most once, so `Σ c_s² ≤ km + m(m−1)`.
- Cauchy–Schwarz then gives `k²m ≤ (N+m−1)(k+m−1)`.

Choosing `m ≈ N^{3/4}` balances two losses: boundary windows sticking out of `[1,N]`, and the
diagonal/short-difference term. The result is `√N + N^{1/4} + ½`.

**Why this stops at `N^{1/4}`.** The barrier theorem shows that `k = √N + N^{1/4}` satisfies
the inequality for every `m`, so the argument cannot rule it out. Smoothing the window with
weights does not help either: by Cauchy–Schwarz the flat window is optimal. Getting below
`N^{1/4}` needs structural information that pair counts in windows do not capture. The best
known improvement is Balogh–Füredi–Roy, who change only the constant (`0.998`).

```mermaid
flowchart TD
  S["Statement.lean (locked)"] --> B["Basic: attainment, sSup API, sub_inj, counting bound"]
  B --> SC["SmallCases: exact h(N), kernel decide"]
  B --> W["Lindstrom: window counts, sum c_s = km, sum c_s^2 <= km + m(m-1)"]
  W --> WI["window_ineq: k^2 m <= (N+m-1)(k+m-1)"]
  WI --> L1["Lindstrom bound +1"]
  WI --> L2["sharpened bound +1/2"]
  B --> ET["Constructions: p <= h(2p^2)"]
  B --> RZ["Ruzsa: p-1 <= h(p(p-1)); Bertrand: sqrt(N)/2 <= h(N)"]
  L2 --> TS["Frontier: two-sided bound on N = p(p-1)"]
  RZ --> TS
  WI -.->|"same inequality shape"| BAR["Frontier: window_barrier, k = sqrt N + N^(1/4) passes for all m"]
  BAR --> OPEN["Open: N^(1/4) to N^eps (Erdos #30)"]
```

## Layer B — Exact statements (verbatim Lean)

```lean
theorem exists_isSidonIn_card_eq_max (N : ℕ) :
    ∃ A : Finset ℕ, IsSidonIn N A ∧ A.card = maxSidonSize N
theorem card_mul_card_sub_one_le {N : ℕ} {A : Finset ℕ} (h : IsSidonIn N A) :
    A.card * (A.card - 1) ≤ 2 * (N - 1)
theorem maxSidonSize_twelve : maxSidonSize 12 = 5
theorem window_ineq {N m : ℕ} {A : Finset ℕ} (h : IsSidonIn N A) (hm : 1 ≤ m) :
    A.card ^ 2 * m ≤ (N + m - 1) * (A.card + m - 1)
theorem maxSidonSize_le_lindstrom (N : ℕ) :
    (maxSidonSize N : ℝ) ≤ Real.sqrt N + (N : ℝ) ^ ((1 : ℝ) / 4) + 1
theorem maxSidonSize_le_sqrt_add_rpow_add_half (N : ℕ) :
    (maxSidonSize N : ℝ) ≤ Real.sqrt N + (N : ℝ) ^ ((1 : ℝ) / 4) + 1 / 2
theorem prime_le_maxSidonSize {p : ℕ} (hp : p.Prime) : p ≤ maxSidonSize (2 * p ^ 2)
theorem prime_sub_one_le_maxSidonSize {p : ℕ} (hp : p.Prime) :
    p - 1 ≤ maxSidonSize (p * (p - 1))
theorem sqrt_div_two_le_maxSidonSize (N : ℕ) : Nat.sqrt N / 2 ≤ maxSidonSize N
theorem window_barrier {u : ℕ} (hu : 2 ≤ u) {m : ℕ} (hm : 1 ≤ m) :
    (u ^ 2 + u) ^ 2 * m ≤ (u ^ 4 + m - 1) * (u ^ 2 + u + m - 1)
```

### Kernel receipts (verbatim excerpt of `receipts/final_audit.txt`, Phase 2 complete)

```
Audited modules: Erdos30/Statement.lean Erdos30/Basic.lean Erdos30/SmallCases.lean Erdos30/Lindstrom.lean Erdos30/Constructions.lean Erdos30/Ruzsa.lean Erdos30/Frontier.lean Erdos30/Delsarte.lean Erdos30/DelsarteCerts.lean
BUILD: PASS
TOKENS: PASS (none of sorry/admit/axiom/unsafe/partial/implemented_by/native_decide/extern/opaque)
'Erdos30.window_barrier' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos30.delsarte_sidon_ineq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos30.maxSidonSize_le_of_delsarte' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos30.maxSidonSize_81' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos30.window_barrier_beaten_16' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos30.window_barrier_beaten_81' depends on axioms: [propext, Classical.choice, Quot.sound]
AXIOMS: PASS (117 declarations; only propext / Classical.choice / Quot.sound)
=== OVERALL: PASS ===
```

Reproduce: `./scripts/audit_axioms.sh`, `lake env lean scripts/AxCheck.lean`, and `python3 verify/verify_receipt.py --read-only`.

## Computational exploration (Horizon 3)

- `scripts/sidon_explorer.c` computes exact `h(N)` for `N ≤ 90` by exhaustive DFS; the values
  match the optimal Golomb ruler table. `scripts/explore.py` re-checks every witness and writes
  `data/explorer_table.md`.
- Over all checked N there are 0 violations of the proved bounds. The integer window bound
  `W(N)` equals `h(N)` at N = 73–76 and at many small N.
- `scripts/window_constant_scan.py`: `max_N [W(N) − √N − N^{1/4}] ≈ 0.4894` (N = 1 867 442,
  re-checked over all `m`). So `+½` is essentially optimal for this method.

## Phase 2 Update (2026-12-07 — Kernel-Checked Delsarte Certificates up to `N = 81`)

- **Promoted from `wip/` to audited `Erdos30/` surface:** `Erdos30/Delsarte.lean` (`pyT_pd`, `certG_pd`, `delsarte_sidon_ineq`, `certRHSFast_eq`, `maxSidonSize_le_of_delsarte`, `le_maxSidonSize_of_list`) and `Erdos30/DelsarteCerts.lean` (`9` kernel-checked exact integer Delsarte certificates at `N ∈ {17, 24, 30, 32, 42, 50, 54, 67, 81}`, `10` exact equalities `maxSidonSize_16..81`, and formal barrier separations `window_barrier_beaten_16` and `window_barrier_beaten_81`).
- **Updated audit (`./scripts/audit_axioms.sh` & `scripts/AxCheck.lean`):** `1,835` Lean LOC across `10` modules, **`117 / 117` declarations PASS** (zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`; `3.2 s` build for all 9 certificates).
- **Verified primary citations (`paper/references.bib`):** All 11 references live-verified against Crossref/OpenAlex/arXiv, including Singer (1938), Erdős–Turán (1941), Lindström (1969), Delsarte (1973), Ruzsa (1993), O'Bryant (2004), Cilleruelo (2010), Balogh–Füredi–Roy (2023), and Hulak–Ramos–de Queiroz (`arXiv:2605.03274`, May 2026 — explicitly credited for prior Lean 4 Singer/Lindström formalization).

## Epistemic hygiene

- **Proved in Lean (`117` declarations):** everything in the headline table, plus the Delsarte certificate checker, exact `maxSidonSize N = k - 1` for `N ∈ {16, 17, 24, 30, 32, 42, 50, 54, 67, 81}`, and formal window-barrier separations at `N = 16` and `N = 81`.
- **Computed, not kernel-checked:** exact `h(N)` for remaining `N ≤ 90` outside `{1..4, 6, 7, 11, 12, 16, 17, 24, 30, 32, 42, 50, 54, 67, 81}`, explorer statistics, and the `0.4894` constant scan.
- **Proof sketch only:** weighted windows are no better than the flat window (Cauchy–Schwarz optimality).
- **Literature attributions:** Re-verified against primary bibliographic records (Crossref, OpenAlex, arXiv) in `paper/references.bib`.

## Unchecked boundaries

- Singer `h(q²+q+1) ≥ q+1` (prime powers) was not formalized here (formalized in Lean 4 by Hulak–Ramos–de Queiroz, `arXiv:2605.03274`).
- Balogh–Füredi–Roy `0.998 N^{1/4}` was not formalized.
- `window_barrier` is stated for perfect fourth powers `N = u⁴` and for the exact inequality `window_ineq`. It is sharp to within +1: the auditor checked that `k = u²+u+1` fails for some `m`.
- Exact integer Delsarte certificates break the sliding-window barrier at finite `N ≤ 81` (including `N = 16, 81`), but do not asymptotically resolve Erdős #30.

## Audit trail

- `receipts/final_audit.txt`: live `./scripts/audit_axioms.sh` receipt (`117/117` declarations, zero forbidden tokens, strictly standard axioms).
- `verify/verification_receipt.json`: deterministic machine-readable receipt produced by `python3 verify/verify_receipt.py`.
