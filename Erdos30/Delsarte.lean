import Erdos30.SmallCases

/-!
# Exact Integer Rational-Rotation Delsarte Certificates for Sidon Sets

This module develops a kernel-checked certificate verifier for Sidon upper bounds
`maxSidonSize N ≤ k` based on Delsarte's positive-definite linear-programming method
instantiated at rational angles from Pythagorean triples `(p, q, r)` with `p² + q² = r²`.

## Mathematical construction
For each Pythagorean triple `(p, q, r)` and integer weight `m : ℕ`, define
  `T(d) = r^(2N - d) · Re((p + q i)^d) ∈ ℤ`  and  `G(d) = ∑_j m_j T_j(d) ∈ ℤ`.
Setting `u_a = r^(N - a) (p + q i)^a ∈ ℂ` gives `T(|a - b|) = Re(u_a · conj u_b)` for all
`a, b ≤ N`, whence `∑_{a,b ∈ A} G(|a - b|) = ∑_j m_j ‖∑_{a ∈ A} u_j(a)‖² ≥ 0`.
For any Sidon set `A ⊆ [1, N]` of cardinality `k'`, the `k'(k' - 1)/2` positive differences
`a - b` (`b < a`) are pairwise distinct elements of `[1, N - 1]`. Hence for every `τ ∈ ℤ`,
  `0 ≤ k' G(0) + k'(k' - 1) τ + 2 ∑_{d = 1}^{N - 1} max(G(d) - τ, 0)`.
Whenever this integer right-hand side is strictly negative at `k' = k + 1`, no Sidon subset
of `[1, N]` has size `k + 1`, and by subset monotonicity `maxSidonSize N ≤ k`.

## Fast kernel evaluation
`certRHSFast` computes the exact same integer expression in `O(|C| · N)` integer operations
on pure `List ℤ` (avoiding symbolic `Finset` reduction), allowing Lean's kernel to check
certificates up to `N = 81` via pure `decide` / `rfl` without `native_decide`.
-/

namespace Erdos30

open Finset

/-! ### Part 1: Gaussian integer powers and rational-rotation Toeplitz kernels -/

/-- `(p + q i)^n` as a pair of integers `(real part, imaginary part)`. -/
def gpow (p q : ℤ) : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 =>
    match gpow p q n with
    | (a, b) => (a * p - b * q, a * q + b * p)

/-- Rational-rotation Toeplitz kernel `T(d) = r^(2N - d) · Re((p + q i)^d)`. -/
def pyT (p q : ℤ) (r N d : ℕ) : ℤ := (r : ℤ) ^ (2 * N - d) * (gpow p q d).1

/-- Certificate kernel `G(d) = Σ_j m_j T_j(d)` for a list of `(p, q, r, m)`. -/
def certG (C : List (ℤ × ℤ × ℕ × ℕ)) (N d : ℕ) : ℤ :=
  (C.map fun c => (c.2.2.2 : ℤ) * pyT c.1 c.2.1 c.2.2.1 N d).sum

theorem gpow_complex (p q : ℤ) (n : ℕ) :
    ((gpow p q n).1 : ℂ) + ((gpow p q n).2 : ℂ) * Complex.I = ((p : ℂ) + (q : ℂ) * Complex.I) ^ n := by
  induction n with
  | zero => simp [gpow]
  | succ n ih =>
    have e : gpow p q (n + 1) = ((gpow p q n).1 * p - (gpow p q n).2 * q,
        (gpow p q n).1 * q + (gpow p q n).2 * p) := by
      show (match gpow p q n with | (a, b) => (a * p - b * q, a * q + b * p)) = _
      rcases gpow p q n with ⟨a, b⟩; rfl
    rw [e, pow_succ, ← ih]
    push_cast
    apply Complex.ext <;> simp

theorem gpow_re (p q : ℤ) (n : ℕ) :
    (((p : ℂ) + (q : ℂ) * Complex.I) ^ n).re = ((gpow p q n).1 : ℝ) := by
  rw [← gpow_complex]; simp

/-- Key identity: for `b ≤ a ≤ N`, `Re(u_a · conj u_b) = T(a - b)` with
`u_a = r^(N - a) (p + q i)^a`. -/
theorem pyT_eq_re {p q : ℤ} {r : ℕ} (hpqr : p ^ 2 + q ^ 2 = (r : ℤ) ^ 2) {N a b : ℕ}
    (hba : b ≤ a) (haN : a ≤ N) :
    ((pyT p q r N (a - b) : ℤ) : ℝ) =
      (((r : ℂ) ^ (N - a) * ((p : ℂ) + q * Complex.I) ^ a) *
        (starRingEnd ℂ) ((r : ℂ) ^ (N - b) * ((p : ℂ) + q * Complex.I) ^ b)).re := by
  set z : ℂ := (p : ℂ) + q * Complex.I with hz
  have hnorm : z * (starRingEnd ℂ) z = ((r : ℝ) ^ 2 : ℝ) := by
    rw [Complex.mul_conj]
    congr 1
    rw [Complex.normSq_apply]
    simp only [hz, Complex.add_re, Complex.intCast_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.intCast_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
      Complex.mul_im, zero_add]
    have : ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) = ((r : ℝ)) ^ 2 := by exact_mod_cast hpqr
    nlinarith [this]
  have hsplit : z ^ a = z ^ (a - b) * z ^ b := by rw [← pow_add]; congr 1; omega
  have hcalc : ((r : ℂ) ^ (N - a) * z ^ a) * (starRingEnd ℂ) ((r : ℂ) ^ (N - b) * z ^ b)
      = ((r : ℂ) ^ (2 * N - (a - b))) * z ^ (a - b) := by
    rw [map_mul, map_pow, map_pow, Complex.conj_natCast, hsplit]
    have : (r : ℂ) ^ (N - a) * (z ^ (a - b) * z ^ b) * ((r : ℂ) ^ (N - b) * (starRingEnd ℂ) z ^ b)
        = (r : ℂ) ^ (N - a) * (r : ℂ) ^ (N - b) * (z * (starRingEnd ℂ) z) ^ b * z ^ (a - b) := by
      rw [mul_pow]; ring
    rw [this, hnorm]
    push_cast
    rw [← pow_mul, ← pow_add, ← pow_add]
    congr 2; omega
  rw [hcalc, pyT]
  push_cast
  rw [show ((r : ℂ) ^ (2 * N - (a - b))) = (((r : ℝ) ^ (2 * N - (a - b)) : ℝ) : ℂ) by push_cast; rfl,
    Complex.re_ofReal_mul, gpow_re]

/-- Positive definiteness of one rational-rotation kernel on `[0, N]`. -/
theorem pyT_pd {p q : ℤ} {r : ℕ} (hpqr : p ^ 2 + q ^ 2 = (r : ℤ) ^ 2) {N : ℕ} {A : Finset ℕ}
    (hA : ∀ a ∈ A, a ≤ N) :
    0 ≤ ∑ a ∈ A, ∑ b ∈ A, pyT p q r N (a - b + (b - a)) := by
  set z : ℂ := (p : ℂ) + q * Complex.I
  set u : ℕ → ℂ := fun a => (r : ℂ) ^ (N - a) * z ^ a with hu
  have key : ∀ a ∈ A, ∀ b ∈ A,
      ((pyT p q r N (a - b + (b - a)) : ℤ) : ℝ) = (u a * (starRingEnd ℂ) (u b)).re := by
    intro a ha b hb
    rcases le_total b a with hba | hab
    · rw [show a - b + (b - a) = a - b by omega]
      exact pyT_eq_re hpqr hba (hA a ha)
    · rw [show a - b + (b - a) = b - a by omega, pyT_eq_re hpqr hab (hA b hb)]
      rw [show u a * (starRingEnd ℂ) (u b) = (starRingEnd ℂ) (u b * (starRingEnd ℂ) (u a)) by
        simp [mul_comm]]
      rw [Complex.conj_re]
  have hsum : ((∑ a ∈ A, ∑ b ∈ A, pyT p q r N (a - b + (b - a)) : ℤ) : ℝ) =
      Complex.normSq (∑ a ∈ A, u a) := by
    push_cast
    rw [sum_congr rfl fun a ha => sum_congr rfl fun b hb => key a ha b hb]
    have hre : (∑ a ∈ A, ∑ b ∈ A, (u a * (starRingEnd ℂ) (u b)).re) =
        ((∑ a ∈ A, u a) * (starRingEnd ℂ) (∑ b ∈ A, u b)).re := by
      rw [map_sum, Finset.sum_mul_sum]
      simp only [Complex.re_sum]
    rw [hre, Complex.mul_conj, Complex.ofReal_re]
  have hnn : (0 : ℝ) ≤ ((∑ a ∈ A, ∑ b ∈ A, pyT p q r N (a - b + (b - a)) : ℤ) : ℝ) := by
    rw [hsum]; exact Complex.normSq_nonneg _
  exact_mod_cast hnn

/-- Positive definiteness of a nonnegative integer linear combination of Pythagorean kernels. -/
theorem certG_pd {C : List (ℤ × ℤ × ℕ × ℕ)}
    (hC : ∀ c ∈ C, c.1 ^ 2 + c.2.1 ^ 2 = (c.2.2.1 : ℤ) ^ 2)
    {N : ℕ} {A : Finset ℕ} (hA : ∀ a ∈ A, a ≤ N) :
    0 ≤ ∑ a ∈ A, ∑ b ∈ A, certG C N (a - b + (b - a)) := by
  induction C with
  | nil => simp [certG]
  | cons c cs ih =>
    have hc : c.1 ^ 2 + c.2.1 ^ 2 = (c.2.2.1 : ℤ) ^ 2 := hC c List.mem_cons_self
    have hcs : ∀ x ∈ cs, x.1 ^ 2 + x.2.1 ^ 2 = (x.2.2.1 : ℤ) ^ 2 :=
      fun x hx => hC x (List.mem_cons_of_mem c hx)
    have hsplit : ∀ d, certG (c :: cs) N d =
        (c.2.2.2 : ℤ) * pyT c.1 c.2.1 c.2.2.1 N d + certG cs N d := by
      intro d; simp [certG]
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
    exact add_nonneg (mul_nonneg (Int.natCast_nonneg _) (pyT_pd hc hA)) (ih hcs)

/-! ### Part 2: Delsarte inequality for Sidon sets -/

/-- Split a symmetric double sum `∑_{a,b ∈ A} f(|a - b|)` into diagonal plus twice the
strictly ordered off-diagonal pairs `posPairs A`. -/
theorem sum_abs_diff_eq (A : Finset ℕ) (f : ℕ → ℤ) :
    ∑ a ∈ A, ∑ b ∈ A, f (a - b + (b - a)) =
      (A.card : ℤ) * f 0 + 2 * ∑ p ∈ posPairs A, f (p.1 - p.2) := by
  classical
  rw [← Finset.sum_product']
  have hpart : A ×ˢ A = A.diag ∪ A.offDiag := (Finset.diag_union_offDiag A).symm
  rw [hpart, Finset.sum_union (Finset.disjoint_diag_offDiag A)]
  have hdiag : ∑ p ∈ A.diag, f (p.1 - p.2 + (p.2 - p.1)) = (A.card : ℤ) * f 0 := by
    rw [Finset.sum_diag]
    simp
  have hoff_split : A.offDiag = posPairs A ∪ (A ×ˢ A).filter (fun p => p.1 < p.2) := by
    ext ⟨x, y⟩
    simp only [Finset.mem_offDiag, posPairs, Finset.mem_union, Finset.mem_filter,
      Finset.mem_product]
    constructor
    · rintro ⟨hx, hy, hxy⟩
      rcases Nat.lt_or_gt_of_ne hxy with h | h
      · exact Or.inr ⟨⟨hx, hy⟩, h⟩
      · exact Or.inl ⟨⟨hx, hy⟩, h⟩
    · rintro (⟨⟨hx, hy⟩, h⟩ | ⟨⟨hx, hy⟩, h⟩) <;> exact ⟨hx, hy, by omega⟩
  have hdisj : Disjoint (posPairs A) ((A ×ˢ A).filter (fun p => p.1 < p.2)) := by
    rw [Finset.disjoint_left]
    intro p hp hq
    simp only [posPairs, Finset.mem_filter] at hp hq
    omega
  have hpos : ∑ p ∈ posPairs A, f (p.1 - p.2 + (p.2 - p.1)) = ∑ p ∈ posPairs A, f (p.1 - p.2) := by
    refine Finset.sum_congr rfl fun p hp => ?_
    simp only [posPairs, Finset.mem_filter] at hp
    congr 1; omega
  have hneg : ∑ p ∈ (A ×ˢ A).filter (fun p => p.1 < p.2), f (p.1 - p.2 + (p.2 - p.1)) =
      ∑ p ∈ posPairs A, f (p.1 - p.2) := by
    refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [posPairs, Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
    · intro p _ q _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.2 h.1
    · intro q hq
      simp only [posPairs, Finset.mem_filter, Finset.mem_product] at hq
      exact ⟨(q.2, q.1), by simp [Finset.mem_filter, hq.1.1, hq.1.2, hq.2], rfl⟩
    · intro p hp
      simp only [Finset.mem_filter] at hp
      congr 1; omega
  rw [hdiag, hoff_split, Finset.sum_union hdisj, hpos, hneg]
  ring

/-- Core Delsarte inequality for any Sidon subset `A ⊆ [1, N]`, Pythagorean certificate `C`,
and threshold `τ ∈ ℤ`. -/
theorem delsarte_sidon_ineq {C : List (ℤ × ℤ × ℕ × ℕ)}
    (hC : ∀ c ∈ C, c.1 ^ 2 + c.2.1 ^ 2 = (c.2.2.1 : ℤ) ^ 2)
    {N : ℕ} {A : Finset ℕ} (hA : IsSidonIn N A) (τ : ℤ) :
    0 ≤ (A.card : ℤ) * certG C N 0 + ((A.card * (A.card - 1) : ℕ) : ℤ) * τ +
      2 * ∑ d ∈ Finset.Icc 1 (N - 1), max (certG C N d - τ) 0 := by
  classical
  have hleN : ∀ a ∈ A, a ≤ N := fun a ha => (Finset.mem_Icc.1 (hA.1 ha)).2
  have hpd := certG_pd hC hleN
  rw [sum_abs_diff_eq] at hpd
  have hstep : ∑ p ∈ posPairs A, certG C N (p.1 - p.2) ≤
      ((posPairs A).card : ℤ) * τ + ∑ p ∈ posPairs A, max (certG C N (p.1 - p.2) - τ) 0 := by
    have hpt : ∀ p ∈ posPairs A,
        certG C N (p.1 - p.2) ≤ τ + max (certG C N (p.1 - p.2) - τ) 0 := by
      intro p _
      have := le_max_left (certG C N (p.1 - p.2) - τ) 0
      linarith
    calc
      ∑ p ∈ posPairs A, certG C N (p.1 - p.2)
          ≤ ∑ p ∈ posPairs A, (τ + max (certG C N (p.1 - p.2) - τ) 0) :=
            Finset.sum_le_sum hpt
      _ = ((posPairs A).card : ℤ) * τ + ∑ p ∈ posPairs A, max (certG C N (p.1 - p.2) - τ) 0 := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1 - p.2) (posPairs A : Set (ℕ × ℕ)) := by
    rintro ⟨a, b⟩ hp ⟨c, d⟩ hq he
    simp only [posPairs, Finset.coe_filter, Finset.mem_product, Set.mem_ofPred_eq] at hp hq
    obtain ⟨h1, h2⟩ := hA.2.sub_inj hp.1.1 hp.1.2 hq.1.1 hq.1.2 hp.2 hq.2 he
    simp [h1, h2]
  have hsub : (posPairs A).image (fun p => p.1 - p.2) ⊆ Finset.Icc 1 (N - 1) := by
    intro d hd
    rcases Finset.mem_image.1 hd with ⟨⟨a, b⟩, hp, rfl⟩
    simp only [posPairs, Finset.mem_filter, Finset.mem_product] at hp
    have ha := Finset.mem_Icc.1 (hA.1 hp.1.1)
    have hb := Finset.mem_Icc.1 (hA.1 hp.1.2)
    simp only [Finset.mem_Icc]; omega
  have himg : ∑ p ∈ posPairs A, max (certG C N (p.1 - p.2) - τ) 0 ≤
      ∑ d ∈ Finset.Icc 1 (N - 1), max (certG C N d - τ) 0 := by
    rw [← Finset.sum_image (f := fun d => max (certG C N d - τ) 0) (fun x hx y hy h => hinj hx hy h)]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun d _ _ => le_max_right _ _
  have hcard : 2 * ((posPairs A).card : ℤ) = ((A.card * (A.card - 1) : ℕ) : ℤ) := by
    have := card_posPairs_mul_two A
    exact_mod_cast (by omega : 2 * (posPairs A).card = A.card * (A.card - 1))
  have h2 : 2 * ∑ p ∈ posPairs A, certG C N (p.1 - p.2) ≤
      ((A.card * (A.card - 1) : ℕ) : ℤ) * τ +
        2 * ∑ d ∈ Finset.Icc 1 (N - 1), max (certG C N d - τ) 0 := by
    have hmul : 2 * (((posPairs A).card : ℤ) * τ) = ((A.card * (A.card - 1) : ℕ) : ℤ) * τ := by
      rw [← mul_assoc, hcard]
    linarith [hstep, himg, hmul]
  linarith [hpd, h2]

/-- Raw certificate-checker theorem on `Finset.Icc 1 (N - 1)`. -/
theorem maxSidonSize_le_of_delsarte_sum {C : List (ℤ × ℤ × ℕ × ℕ)}
    (hC : ∀ c ∈ C, c.1 ^ 2 + c.2.1 ^ 2 = (c.2.2.1 : ℤ) ^ 2)
    {N k : ℕ} {τ : ℤ}
    (hneg : ((k + 1 : ℕ) : ℤ) * certG C N 0 + (((k + 1) * k : ℕ) : ℤ) * τ +
      2 * ∑ d ∈ Finset.Icc 1 (N - 1), max (certG C N d - τ) 0 < 0) :
    maxSidonSize N ≤ k := by
  refine maxSidonSize_le fun A hA => ?_
  by_contra hlt
  have hk1 : k + 1 ≤ A.card := by omega
  obtain ⟨B, hBA, hBc⟩ := Finset.exists_subset_card_eq hk1
  have hB : IsSidonIn N B := ⟨hBA.trans hA.1, hA.2.subset hBA⟩
  have hineq := delsarte_sidon_ineq hC hB τ
  rw [hBc, Nat.add_sub_cancel] at hineq
  linarith

/-! ### Part 3: Fast `O(|C| · N)` computable kernel evaluator on `List ℤ` -/

/-- Iteratively compute `[(gpow p q s).1, ..., (gpow p q (s + n - 1)).1]` in `O(n)` steps. -/
def reListGo (p q a b : ℤ) : ℕ → List ℤ
  | 0 => []
  | n + 1 => a :: reListGo p q (a * p - b * q) (a * q + b * p) n

theorem reListGo_length (p q a b : ℤ) (n : ℕ) : (reListGo p q a b n).length = n := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih => simp [reListGo, ih]

theorem reListGo_getElem (p q : ℤ) (s n : ℕ) :
    ∀ (i : ℕ) (hi : i < (reListGo p q (gpow p q s).1 (gpow p q s).2 n).length),
      (reListGo p q (gpow p q s).1 (gpow p q s).2 n)[i] = (gpow p q (s + i)).1 := by
  induction n generalizing s with
  | zero => intro i hi; simp [reListGo] at hi
  | succ n ih =>
    intro i hi
    cases i with
    | zero => simp [reListGo]
    | succ i =>
      have hstep : gpow p q (s + 1) =
          ((gpow p q s).1 * p - (gpow p q s).2 * q, (gpow p q s).1 * q + (gpow p q s).2 * p) := by
        show (match gpow p q s with | (a, b) => (a * p - b * q, a * q + b * p)) = _
        rcases gpow p q s with ⟨a, b⟩; rfl
      have h1 : (gpow p q s).1 * p - (gpow p q s).2 * q = (gpow p q (s + 1)).1 := by rw [hstep]
      have h2 : (gpow p q s).1 * q + (gpow p q s).2 * p = (gpow p q (s + 1)).2 := by rw [hstep]
      simp only [reListGo, List.getElem_cons_succ, h1, h2]
      have hi' : i < (reListGo p q (gpow p q (s + 1)).1 (gpow p q (s + 1)).2 n).length := by
        rw [reListGo_length]; rw [reListGo_length] at hi; omega
      rw [ih (s + 1) i hi', show s + 1 + i = s + (i + 1) by omega]

/-- Iteratively compute `[acc, acc * r, ..., acc * r^(n - 1)]`. -/
def rpowRev (r acc : ℤ) : ℕ → List ℤ
  | 0 => []
  | n + 1 => acc :: rpowRev r (acc * r) n

theorem rpowRev_length (r acc : ℤ) (n : ℕ) : (rpowRev r acc n).length = n := by
  induction n generalizing acc with
  | zero => rfl
  | succ n ih => simp [rpowRev, ih]

theorem rpowRev_getElem (r acc : ℤ) (n : ℕ) :
    ∀ (i : ℕ) (hi : i < (rpowRev r acc n).length),
      (rpowRev r acc n)[i] = acc * r ^ i := by
  induction n generalizing acc with
  | zero => intro i hi; simp [rpowRev] at hi
  | succ n ih =>
    intro i hi
    cases i with
    | zero => simp [rpowRev]
    | succ i =>
      simp only [rpowRev, List.getElem_cons_succ]
      have hi' : i < (rpowRev r (acc * r) n).length := by
        rw [rpowRev_length]; rw [rpowRev_length] at hi; omega
      rw [ih (acc * r) i hi', pow_succ']; ring

/-- Vector `[pyT p q r N 0, ..., pyT p q r N (N - 1)]` computed in `O(N)` integer ops. -/
def tripleList (p q : ℤ) (r N : ℕ) : List ℤ :=
  List.zipWith (· * ·) (rpowRev (r : ℤ) ((r : ℤ) ^ (N + 1)) N).reverse (reListGo p q 1 0 N)

theorem tripleList_length (p q : ℤ) (r N : ℕ) : (tripleList p q r N).length = N := by
  simp [tripleList, rpowRev_length, reListGo_length]

theorem tripleList_getElem (p q : ℤ) (r N d : ℕ) (hd : d < (tripleList p q r N).length) :
    (tripleList p q r N)[d] = pyT p q r N d := by
  have hdN : d < N := by rw [tripleList_length] at hd; exact hd
  simp only [tripleList, List.getElem_zipWith]
  have hrlen : (rpowRev (r : ℤ) ((r : ℤ) ^ (N + 1)) N).length = N := rpowRev_length _ _ _
  have hrev_idx : N - 1 - d < (rpowRev (r : ℤ) ((r : ℤ) ^ (N + 1)) N).length := by omega
  have h1 : (rpowRev (r : ℤ) ((r : ℤ) ^ (N + 1)) N).reverse[d]'(by simp [hrlen]; omega) =
      (r : ℤ) ^ (2 * N - d) := by
    rw [List.getElem_reverse]
    simp only [hrlen]
    rw [rpowRev_getElem (r : ℤ) ((r : ℤ) ^ (N + 1)) N (N - 1 - d) hrev_idx, ← pow_add]
    congr 1; omega
  have h2 : (reListGo p q 1 0 N)[d]'(by rw [reListGo_length]; exact hdN) = (gpow p q d).1 := by
    have h := reListGo_getElem p q 0 N d (by rw [reListGo_length]; exact hdN)
    simpa [gpow] using h
  rw [h1, h2, pyT]

/-- Vector `[certG C N 0, ..., certG C N (N - 1)]` computed in `O(|C| · N)` integer ops. -/
def certList (C : List (ℤ × ℤ × ℕ × ℕ)) (N : ℕ) : List ℤ :=
  match C with
  | [] => List.replicate N (0 : ℤ)
  | c :: cs =>
    List.zipWith (fun x y => (c.2.2.2 : ℤ) * x + y) (tripleList c.1 c.2.1 c.2.2.1 N) (certList cs N)

theorem certList_length (C : List (ℤ × ℤ × ℕ × ℕ)) (N : ℕ) : (certList C N).length = N := by
  induction C with
  | nil => simp [certList]
  | cons c cs ih => simp [certList, tripleList_length, ih]

theorem certList_getElem (C : List (ℤ × ℤ × ℕ × ℕ)) (N d : ℕ) (hd : d < (certList C N).length) :
    (certList C N)[d] = certG C N d := by
  have hdN : d < N := by rw [certList_length] at hd; exact hd
  induction C with
  | nil => simp [certList, certG]
  | cons c cs ih =>
    simp only [certList, List.getElem_zipWith]
    have h1 := tripleList_getElem c.1 c.2.1 c.2.2.1 N d (by rw [tripleList_length]; exact hdN)
    have h2 := ih (by rw [certList_length]; exact hdN)
    rw [h1, h2]
    simp [certG]

/-- Sum of `max (g - τ) 0` over a list of integers. -/
def posExcessSum (τ : ℤ) : List ℤ → ℤ
  | [] => 0
  | g :: gs => max (g - τ) 0 + posExcessSum τ gs

theorem posExcessSum_eq_sum_range (τ : ℤ) (L : List ℤ) :
    posExcessSum τ L = ∑ i ∈ Finset.range L.length, max (L[i]! - τ) 0 := by
  induction L with
  | nil => simp [posExcessSum]
  | cons g gs ih =>
    simp only [posExcessSum, List.length_cons, Finset.sum_range_succ']
    rw [ih]
    have h0 : (g :: gs)[0]! = g := rfl
    have htail : ∀ i ∈ Finset.range gs.length, (g :: gs)[i + 1]! = gs[i]! := by
      intro i hi
      have hlt : i < gs.length := Finset.mem_range.1 hi
      simp [getElem!_pos, hlt]
    rw [h0, add_comm]
    exact congrArg (· + max (g - τ) 0) (Finset.sum_congr rfl fun i hi => by rw [htail i hi])

/-- Computable `O(|C| · N)` Delsarte RHS for cardinality `k'`. -/
def certRHSFast (C : List (ℤ × ℤ × ℕ × ℕ)) (N k' : ℕ) (τ : ℤ) : ℤ :=
  match certList C N with
  | [] => 0
  | g0 :: gs => (k' : ℤ) * g0 + ((k' * (k' - 1) : ℕ) : ℤ) * τ + 2 * posExcessSum τ gs

theorem certRHSFast_eq (C : List (ℤ × ℤ × ℕ × ℕ)) {N : ℕ} (hN : 1 ≤ N) (k' : ℕ) (τ : ℤ) :
    certRHSFast C N k' τ =
      (k' : ℤ) * certG C N 0 + ((k' * (k' - 1) : ℕ) : ℤ) * τ +
        2 * ∑ d ∈ Finset.Icc 1 (N - 1), max (certG C N d - τ) 0 := by
  have hlen : (certList C N).length = N := certList_length C N
  cases hcl : certList C N with
  | nil => rw [hcl] at hlen; simp at hlen; omega
  | cons g0 gs =>
    simp only [certRHSFast, hcl]
    have hg0 : g0 = certG C N 0 := by
      have h := certList_getElem C N 0 (by rw [hlen]; omega)
      simpa [hcl] using h
    have hgslen : gs.length = N - 1 := by
      rw [hcl] at hlen; simp at hlen; omega
    have hsum : posExcessSum τ gs = ∑ d ∈ Finset.Icc 1 (N - 1), max (certG C N d - τ) 0 := by
      rw [posExcessSum_eq_sum_range, hgslen]
      refine Finset.sum_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
      · intro i hi
        rw [Finset.mem_range] at hi
        rw [Finset.mem_Icc]; omega
      · intro i _ j _ h; omega
      · intro d hd
        rw [Finset.mem_Icc] at hd
        exact ⟨d - 1, Finset.mem_range.2 (by omega), by omega⟩
      · intro i hi
        rw [Finset.mem_range] at hi
        have hi_gs : i < gs.length := by omega
        have hgi : gs[i]! = certG C N (i + 1) := by
          rw [getElem!_pos gs i hi_gs]
          have h := certList_getElem C N (i + 1) (by rw [hlen]; omega)
          simpa [hcl] using h
        rw [hgi]
    rw [hg0, hsum]

/-- Computable Boolean check that every entry in `C` is a Pythagorean triple `p² + q² = r²`. -/
def allPythagorean (C : List (ℤ × ℤ × ℕ × ℕ)) : Bool :=
  C.all fun c => decide (c.1 ^ 2 + c.2.1 ^ 2 = (c.2.2.1 : ℤ) ^ 2)

theorem allPythagorean_sound {C : List (ℤ × ℤ × ℕ × ℕ)} (h : allPythagorean C = true) :
    ∀ c ∈ C, c.1 ^ 2 + c.2.1 ^ 2 = (c.2.2.1 : ℤ) ^ 2 := by
  intro c hc
  have h1 := List.all_eq_true.1 h c hc
  exact of_decide_eq_true h1

/-- **Master kernel-checked Delsarte certificate theorem.**
If every triple in `C` satisfies `p² + q² = r²` and `certRHSFast C N (k + 1) τ < 0`,
then `maxSidonSize N ≤ k`. Checked purely inside Lean's kernel without `native_decide`. -/
theorem maxSidonSize_le_of_delsarte (C : List (ℤ × ℤ × ℕ × ℕ)) (N k : ℕ) (τ : ℤ)
    (hN : 1 ≤ N)
    (hpy : allPythagorean C = true)
    (hneg : decide (certRHSFast C N (k + 1) τ < 0) = true) :
    maxSidonSize N ≤ k := by
  have hlt : certRHSFast C N (k + 1) τ < 0 := of_decide_eq_true hneg
  rw [certRHSFast_eq C hN (k + 1) τ, Nat.add_sub_cancel] at hlt
  exact maxSidonSize_le_of_delsarte_sum (allPythagorean_sound hpy) hlt

/-! ### Part 4: Fast `O(k²)` kernel-checked witness verifier for lower bounds -/

/-- All ordered pairs `(a, b)` with `a` appearing at or before `b` in `L`. -/
def allPairsLe : List ℕ → List (ℕ × ℕ)
  | [] => []
  | x :: xs => (x, x) :: xs.map (fun y => (x, y)) ++ allPairsLe xs

theorem mem_allPairsLe {L : List ℕ} (hL : L.Pairwise (· < ·)) {a b : ℕ}
    (ha : a ∈ L) (hb : b ∈ L) (hab : a ≤ b) : (a, b) ∈ allPairsLe L := by
  induction L with
  | nil => simp at ha
  | cons x xs ih =>
    rw [List.pairwise_cons] at hL
    simp only [List.mem_cons] at ha hb
    simp only [allPairsLe, List.mem_cons, List.mem_append, List.mem_map]
    rcases ha with rfl | ha'
    · rcases hb with rfl | hb'
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr ⟨b, hb', rfl⟩)
    · rcases hb with rfl | hb'
      · have := hL.1 a ha'; omega
      · exact Or.inr (ih hL.2 ha' hb')

theorem eq_of_pairwise_sum_ne {P : List (ℕ × ℕ)}
    (hP : P.Pairwise fun p q => p.1 + p.2 ≠ q.1 + q.2)
    {p q : ℕ × ℕ} (hp : p ∈ P) (hq : q ∈ P) (hsum : p.1 + p.2 = q.1 + q.2) : p = q := by
  induction P with
  | nil => simp at hp
  | cons r rs ih =>
    rw [List.pairwise_cons] at hP
    simp only [List.mem_cons] at hp hq
    rcases hp with rfl | hp' <;> rcases hq with rfl | hq'
    · rfl
    · exact absurd hsum (hP.1 q hq')
    · exact absurd hsum.symm (hP.1 p hp')
    · exact ih hP.2 hp' hq'

/-- Kernel-checked lower bound `L.length ≤ maxSidonSize N` from a strictly increasing
list `L` in `[1, N]` whose unordered pair sums are pairwise distinct. -/
theorem le_maxSidonSize_of_list (N : ℕ) (L : List ℕ)
    (hsorted : L.Pairwise (· < ·))
    (hin : ∀ x ∈ L, 1 ≤ x ∧ x ≤ N)
    (hsums : (allPairsLe L).Pairwise fun p q => p.1 + p.2 ≠ q.1 + q.2) :
    L.length ≤ maxSidonSize N := by
  have hnodup : L.Nodup := hsorted.imp fun h => ne_of_lt h
  have hsid : IsSidonIn N L.toFinset := by
    refine ⟨?_, ?_⟩
    · intro x hx
      rw [List.mem_toFinset] at hx
      rw [Finset.mem_Icc]
      exact hin x hx
    · intro a ha b hb c hc d hd hsum
      rw [List.mem_toFinset] at ha hb hc hd
      rcases le_total a b with hab | hba <;> rcases le_total c d with hcd | hdc
      · have heq := eq_of_pairwise_sum_ne hsums (mem_allPairsLe hsorted ha hb hab)
          (mem_allPairsLe hsorted hc hd hcd) hsum
        exact Or.inl (Prod.mk.inj heq)
      · have heq := eq_of_pairwise_sum_ne hsums (mem_allPairsLe hsorted ha hb hab)
          (mem_allPairsLe hsorted hd hc hdc) (by omega)
        exact Or.inr ⟨(Prod.mk.inj heq).1, (Prod.mk.inj heq).2⟩
      · have heq := eq_of_pairwise_sum_ne hsums (mem_allPairsLe hsorted hb ha hba)
          (mem_allPairsLe hsorted hc hd hcd) (by omega)
        exact Or.inr ⟨(Prod.mk.inj heq).2, (Prod.mk.inj heq).1⟩
      · have heq := eq_of_pairwise_sum_ne hsums (mem_allPairsLe hsorted hb ha hba)
          (mem_allPairsLe hsorted hd hc hdc) (by omega)
        exact Or.inl ⟨(Prod.mk.inj heq).2, (Prod.mk.inj heq).1⟩
  have hle := le_maxSidonSize hsid
  rwa [List.toFinset_card_of_nodup hnodup] at hle

end Erdos30
