# LOCKED SPECIFICATION — Erdős Problem #30 (Sidon Sets)

> **Canonical Specification:** This document records the fixed target definitions in `Erdos30/Statement.lean` against which all theorems and certificates in this repository are checked.

## Upstream Reference
- **Source:** Erdős Problem #30 (`https://www.erdosproblems.com/30`, \$1,000 Erdős prize — **OPEN**).
- **Informal Statement:** Let $h(N)$ be the maximum size of a **Sidon set** $A \subseteq \{1, \dots, N\}$ (a set of integers in $\{1, \dots, N\}$ whose pairwise sums $a + b$ with $a \le b$ are all distinct). Is it true that for every $\varepsilon > 0$,
  $$h(N) = \sqrt{N} + O_\varepsilon(N^\varepsilon)$$
  (equivalently, is the upper error term $h(N) - \sqrt{N} = O_\varepsilon(N^\varepsilon)$, or even $O(1)$)?

## Canonical Formal Definitions (Locked in `Erdos30/Statement.lean`)
- `IsSidon (A : Finset ℕ) : Prop`:
  For all `a ∈ A`, `b ∈ A`, `c ∈ A`, `d ∈ A`, if `a + b = c + d` then `(a = c ∧ b = d) ∨ (a = d ∧ b = c)`.
- `IsSidonIn (N : ℕ) (A : Finset ℕ) : Prop`:
  `A ⊆ Finset.Icc 1 N ∧ IsSidon A`.
- `maxSidonSize (N : ℕ) : ℕ`:
  Maximum cardinality `A.card` over all `A` satisfying `IsSidonIn N A`.
- **Open Conjecture (`Erdos30Conjecture`):**
  For every `ε > 0`, there exists `C > 0` such that for all `N ≥ 1`,
  `(maxSidonSize N : ℝ) ≤ Real.sqrt (N : ℝ) + C * (N : ℝ) ^ ε`.

## Classical and Modern Reference Bounds
1. **Elementary counting bound:** $|A|(|A|-1) \le 2(N-1)$ (hence $|A| \le \sqrt{2N} + 1$).
2. **Erdős–Turán (1941) / Lindström (1969) / Cilleruelo (2010) uniform-window bound:** $h(N) \le \sqrt{N} + N^{1/4} + \tfrac{1}{2}$.
3. **Constructive lower bounds:** Modular parabola ($h(2p^2) \ge p$ for prime $p$), Ruzsa ($h(p(p-1)) \ge p - 1$), and Singer difference sets ($h(q^2 + q + 1) \ge q + 1$ for prime power $q$).
4. **Modern smoothed upper bounds (2023–2026):** Balogh–Füredi–Roy (2023, $0.998$), O'Bryant (2025, $0.99703$), Carter–Hunter–O'Bryant (2025, $0.98183$), Hou–Zhao (2026, $0.9435$), and Carter–O'Bryant–Tao (2026, $h(N) \le \sqrt{N} + 0.945 N^{1/4} + 0.447$ for all $N$), alongside the sharp window-and-table barrier $2\sqrt{2}/3 \approx 0.9428$ of Cintioli (2026). The exponent $1/4 \to \varepsilon$ remains **OPEN**.
