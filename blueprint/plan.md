---
title: "Erdős #30 — Lemma Dependency Blueprint (Horizons 1–3)"
date: 2026-11-28
type: blueprint
tags: [erdos30, sidon, lean4, blueprint]
---

# Blueprint: Erdős Problem #30 (Sidon sets)

Anchor: `SPEC_LOCKED.md` + `Erdos30/Statement.lean` (immutable). Notation: `h(N) = maxSidonSize N`,
`A ⊆ [1,N]` Sidon, `k = |A|`.

## Lemma DAG

```mermaid
flowchart TD
  S["Statement.lean: IsSidon, IsSidonIn, maxSidonSize, Erdos30Conjecture"]

  subgraph H1["Horizon 1 — Basic.lean / SmallCases.lean"]
    B1["card_le_of_isSidonIn: |A| ≤ N"]
    B2["bddAbove + nonempty of the size set"]
    B3["exists_maxSidon: witness attains h(N)"]
    B4["le_maxSidonSize / maxSidonSize_le (sSup API)"]
    B5["IsSidon.subset, isSidon_pair, shift"]
    B6["sub_injective: a-b=c-d ⇒ (a,b)=(c,d) off-diagonal"]
    B7["card_mul_le: k(k-1) ≤ 2(N-1)"]
    B8["non-vacuity witnesses: {1,2,5,7}, {1,2,5,10,12,17}…"]
    B9["sharpness: Icc 1 N not Sidon for N≥3, violates bound"]
    B10["exact h(N), N=1,2,3,4,6,7,11,12 (kernel decide on powersetCard)"]
  end

  subgraph H2["Horizon 2 — Lindstrom.lean / Constructions.lean"]
    L1["window counts c_t, Σ c_t = k m"]
    L2["Σ c_t² ≤ k m + m(m-1) (Sidon ⇒ each difference once)"]
    L3["Cauchy–Schwarz: (k m)² ≤ (N+m-1) Σ c_t²"]
    L4["window_ineq: k² m ≤ (N+m-1)(k+m-1)  (ℕ, exact)"]
    L5["real step: choose m = ⌈N^{3/4}⌉, polynomial positivity in u = N^{1/4}"]
    L6["lindstrom_bound: h(N) ≤ √N + N^{1/4} + 1"]
    C1["parabola a_k = 2pk + (k² mod p) + 1"]
    C2["p ∣ 2(i-k)(i-l) ⇒ collision trivial"]
    C3["h(2p²) ≥ p for every prime p"]
  end

  subgraph H3["Horizon 3 — cycles"]
    X1["explorer: exact h(N), window statistics"]
    X2["sharpened constant via optimized m"]
    X3["further constructions (Ruzsa / Singer) if tractable"]
    X4["barrier analysis: second-moment ⇒ N^{1/4}"]
  end

  S --> B1 --> B2 --> B3 --> B4
  S --> B5 --> B6 --> B7
  B4 --> B10
  B5 --> B10
  B4 --> B7
  B6 --> L2
  L1 --> L3
  L2 --> L3 --> L4 --> L5 --> L6
  B4 --> L6
  C1 --> C2 --> C3
  B4 --> C3
  L4 --> X2
  L6 --> X4
  X1 --> X2
```

## Proof strategy notes

* **H1 counting bound.** For ordered off-diagonal pairs `(a,b)` with `a>b`, the map `(a,b) ↦ a-b`
  is injective (Sidon: `a-b=c-d ⇒ a+d=c+b`), lands in `[1, N-1]`, hence `k(k-1)/2 ≤ N-1`.
* **H2 upper bound (Erdős–Turán sliding window, Lindström constant).** Windows
  `W_s = (s-m, s]`, `s = 1..N+m-1`, `c_s = |A ∩ W_s|`. Each `a` lies in exactly `m` windows, so
  `Σ c_s = km`. `Σ c_s² = Σ_{a,b} #{s : a,b ∈ W_s} ≤ km + Σ_{a≠b} (m-|a-b|)_+ ≤ km + m(m-1)`
  since each nonzero integer difference occurs at most once. Cauchy–Schwarz gives
  `k² m ≤ (N+m-1)(k+m-1)`. With `u = N^{1/4}`, `m = ⌈u³⌉ = u³+δ`, `k₀ = u²+u+1`,
  `m k₀² − (N+m−1)(k₀+m−1) > 0` is a polynomial identity with positive terms, and the quadratic
  is increasing past `k₀`, so `k < k₀`.
* **H2 lower bound.** `a_i = 2pi + (i² mod p) + 1`, `0 ≤ i < p`. Sums determine `i+j` (since the
  residue part is `< 2p`) and `i²+j² mod p`; then `p ∣ 2(i−k)(i−l)`.

## Status (2026-11-28T20:34, commit f76f027)

| Node | Status |
|---|---|
| B1–B10 | ✅ proved (`Basic.lean`, `SmallCases.lean`) |
| L1–L6 | ✅ proved (`Lindstrom.lean`), plus sharpened `+1/2` |
| C1–C3 | ✅ proved (`Constructions.lean`) |
| X1 | ✅ `scripts/sidon_explorer.c`, `scripts/explore.py` |
| X2 | ✅ `+1/2` constant; numerically optimal for the method (≈0.49) |
| X3 | ✅ Ruzsa (`Ruzsa.lean`); ⏸ Singer deferred |
| X4 | ✅ formal barrier `window_barrier` (`Frontier.lean`) + PROOF_LOG stopping analysis |
