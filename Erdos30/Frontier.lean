import Erdos30.Lindstrom
import Erdos30.Ruzsa

/-!
# Horizon 3, Cycle 3 — Frontier summary and a machine-checked barrier for the window method

1. `two_sided_on_ruzsa_sequence`: along `N = p(p-1)` (`p` prime),
   `√N − 1/2 ≤ h(N) ≤ √N + N^{1/4} + 1/2`.
2. `window_barrier`: the exact sliding-window inequality
   `k² m ≤ (N + m − 1)(k + m − 1)` (our `window_ineq`, the engine of the Erdős–Turán /
   Lindström / Cilleruelo-constant bounds) is *satisfied for every window length `m`* by
   `k = u² + u = √N + N^{1/4}` when `N = u⁴`, `u ≥ 2`. Hence no choice of `m` in this
   second-moment argument can ever prove `h(N) < √N + N^{1/4}`; in particular it cannot prove
   any error term `o(N^{1/4})`, let alone the `O_ε(N^ε)` of Erdős #30. Together with
   `card_le_sqrt_add_rpow_add_half`, the method's optimal additive constant on `N = u⁴`
   lies in `[0, 1/2]` (numerically ≈ `0.49`; see `PROOF_LOG.md`, Cycle 1).

Proof of (2): with `B = N + k − 2 − k²` and `C = (N−1)(k−1)`,
`(N+m−1)(k+m−1) − k² m = m² + B m + C` and `4C − B² = 4u⁵ − 8u³ − 5u² ≥ 0` for `u ≥ 2`,
so `4(m² + Bm + C) = (2m + B)² + (4C − B²) ≥ 0`.
-/

namespace Erdos30

/-- Two-sided bound on the Ruzsa sequence `N = p(p-1)`. -/
theorem two_sided_on_ruzsa_sequence {p : ℕ} (hp : p.Prime) :
    Real.sqrt ((p * (p - 1) : ℕ) : ℝ) - 1 / 2 ≤ maxSidonSize (p * (p - 1)) ∧
      (maxSidonSize (p * (p - 1)) : ℝ) ≤
        Real.sqrt ((p * (p - 1) : ℕ) : ℝ) + ((p * (p - 1) : ℕ) : ℝ) ^ ((1 : ℝ) / 4) + 1 / 2 :=
  ⟨sqrt_sub_half_le_maxSidonSize hp, maxSidonSize_le_sqrt_add_rpow_add_half _⟩

/-- Integer form of the barrier: the window inequality holds at `k = u² + u`, `N = u⁴`,
for every integer window length `m`. -/
theorem window_barrier_int {u : ℤ} (hu : 2 ≤ u) (m : ℤ) :
    (u ^ 2 + u) ^ 2 * m ≤ (u ^ 4 + m - 1) * (u ^ 2 + u + m - 1) := by
  have hdisc : 0 ≤ 4 * u ^ 5 - 8 * u ^ 3 - 5 * u ^ 2 := by
    have h1 : 0 ≤ u ^ 2 := sq_nonneg u
    have h2 : 16 ≤ 4 * u ^ 2 := by nlinarith
    have : 4 * u ^ 5 - 8 * u ^ 3 - 5 * u ^ 2 = u ^ 2 * (4 * u ^ 3 - 8 * u - 5) := by ring
    rw [this]
    apply mul_nonneg h1
    nlinarith
  have key : 4 * ((u ^ 4 + m - 1) * (u ^ 2 + u + m - 1) - (u ^ 2 + u) ^ 2 * m)
      = (2 * m + (u ^ 4 + (u ^ 2 + u) - 2 - (u ^ 2 + u) ^ 2)) ^ 2
        + (4 * u ^ 5 - 8 * u ^ 3 - 5 * u ^ 2) := by ring
  nlinarith [sq_nonneg (2 * m + (u ^ 4 + (u ^ 2 + u) - 2 - (u ^ 2 + u) ^ 2))]

/-- **Barrier for the second-moment (sliding-window) method.** For `N = u⁴` with `u ≥ 2` and
every window length `m ≥ 1`, the value `k = u² + u = √N + N^{1/4}` satisfies the exact window
inequality proved in `window_ineq`. So `window_ineq` alone can never certify
`h(N) < √N + N^{1/4}`. -/
theorem window_barrier {u : ℕ} (hu : 2 ≤ u) {m : ℕ} (hm : 1 ≤ m) :
    (u ^ 2 + u) ^ 2 * m ≤ (u ^ 4 + m - 1) * (u ^ 2 + u + m - 1) := by
  have h := window_barrier_int (u := (u : ℤ)) (by exact_mod_cast hu) (m : ℤ)
  have e1 : ((u ^ 4 + m - 1 : ℕ) : ℤ) = (u : ℤ) ^ 4 + m - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have e2 : ((u ^ 2 + u + m - 1 : ℕ) : ℤ) = (u : ℤ) ^ 2 + u + m - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have : (((u ^ 2 + u) ^ 2 * m : ℕ) : ℤ) ≤ (((u ^ 4 + m - 1) * (u ^ 2 + u + m - 1) : ℕ) : ℤ) := by
    rw [Nat.cast_mul, Nat.cast_mul, e1, e2]; push_cast; exact h
  exact_mod_cast this

/-- Consistency check of the barrier with the proved upper bound: the barrier value
`u² + u` is `≤ √N + N^{1/4} + 1/2` (indeed equal to `√N + N^{1/4}`), so the two results
bracket the method's optimal constant in `[0, 1/2]`. -/
theorem barrier_value_eq {u : ℕ} :
    ((u ^ 2 + u : ℕ) : ℝ) = Real.sqrt ((u ^ 4 : ℕ) : ℝ) + ((u ^ 4 : ℕ) : ℝ) ^ ((1 : ℝ) / 4) := by
  have h1 : Real.sqrt ((u ^ 4 : ℕ) : ℝ) = (u : ℝ) ^ 2 := by
    rw [show ((u ^ 4 : ℕ) : ℝ) = ((u : ℝ) ^ 2) ^ 2 by push_cast; ring,
      Real.sqrt_sq (by positivity)]
  have h2 : ((u ^ 4 : ℕ) : ℝ) ^ ((1 : ℝ) / 4) = (u : ℝ) := by
    rw [show ((u ^ 4 : ℕ) : ℝ) = (u : ℝ) ^ (4 : ℕ) by push_cast; ring,
      ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  rw [h1, h2]; push_cast; ring

end Erdos30
