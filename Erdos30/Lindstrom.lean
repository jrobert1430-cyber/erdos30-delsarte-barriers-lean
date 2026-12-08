import Erdos30.Basic

/-!
# Horizon 2 — Erdős–Turán sliding-window bound with Lindström's constant

For a Sidon set `A ⊆ [1,N]` with `k = |A|` and any window length `m ≥ 1`, define for
`s = 0, …, N+m-2` the window count `win A m s = |A ∩ (s+1-m, s+1]|`.

1. `sum_win`        : `Σ_s win = k·m`                       (each `a` lies in exactly `m` windows)
2. `sum_win_sq_le`  : `Σ_s win² ≤ k·m + m(m-1)`              (Sidon ⇒ each difference once)
3. Cauchy–Schwarz   : `(k m)² ≤ (N+m-1) Σ_s win²`
4. `window_ineq`    : `k² m ≤ (N+m-1)(k+m-1)`                 (exact, in `ℕ`)
5. `card_le_lindstrom` : `k ≤ √N + N^{1/4} + 1`             (choose `m = ⌈N^{3/4}⌉`)
-/

namespace Erdos30

open Finset

/-- Window count `|A ∩ (s+1-m, s+1]|`. -/
def win (A : Finset ℕ) (m s : ℕ) : ℕ := (A.filter fun a => (a ≤ s + 1 ∧ s + 1 < a + m)).card

/-- An element `a ∈ [1,N]` lies in exactly `m` of the windows `s ∈ [0, N+m-1)`. -/
theorem card_windows_containing {N m a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N) :
    ((range (N + m - 1)).filter fun s => (a ≤ s + 1 ∧ s + 1 < a + m)).card = m := by
  have : (range (N + m - 1)).filter (fun s => (a ≤ s + 1 ∧ s + 1 < a + m)) = Ico (a - 1) (a - 1 + m) := by
    ext s; simp only [mem_filter, mem_range, mem_Ico]; omega
  rw [this, Nat.card_Ico]; omega

/-- Two elements `b ≤ a` share at most `(b + m) - a` windows. -/
theorem card_windows_containing_two_le {L m a b : ℕ} (hba : b ≤ a) :
    ((range L).filter fun s => (a ≤ s + 1 ∧ s + 1 < a + m) ∧ (b ≤ s + 1 ∧ s + 1 < b + m)).card ≤ (b + m) - a := by
  have hsub : (range L).filter (fun s => (a ≤ s + 1 ∧ s + 1 < a + m) ∧ (b ≤ s + 1 ∧ s + 1 < b + m)) ⊆ Ico (a - 1) (b + m - 1) := by
    intro s hs; simp only [mem_filter, mem_range, mem_Ico] at hs ⊢; omega
  refine (card_le_card hsub).trans ?_
  rw [Nat.card_Ico]; omega

theorem sum_win {N m : ℕ} {A : Finset ℕ} (hA : A ⊆ Icc 1 N) :
    ∑ s ∈ range (N + m - 1), win A m s = A.card * m := by
  unfold win
  simp_rw [card_filter]
  rw [sum_comm]
  rw [card_eq_sum_ones, sum_mul]
  refine sum_congr rfl fun a ha => ?_
  have h := mem_Icc.1 (hA ha)
  rw [← card_filter, card_windows_containing h.1 h.2, one_mul]

/-- The symmetric "shared windows" bound `φ(a,b) = (min a b + m) - max a b`. -/
def phi (m a b : ℕ) : ℕ := (min a b + m) - max a b

theorem sum_win_sq_eq {L m : ℕ} (A : Finset ℕ) :
    ∑ s ∈ range L, win A m s ^ 2 =
      ∑ a ∈ A, ∑ b ∈ A, ((range L).filter fun s => (a ≤ s + 1 ∧ s + 1 < a + m) ∧ (b ≤ s + 1 ∧ s + 1 < b + m)).card := by
  unfold win
  simp_rw [sq, card_filter, sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  refine sum_congr rfl fun s _ => ?_
  by_cases h1 : (a ≤ s + 1 ∧ s + 1 < a + m) <;> by_cases h2 : (b ≤ s + 1 ∧ s + 1 < b + m) <;> simp [h1, h2]

/-- `Σ_{d ∈ [1,m)} (m-d) · 2 = m(m-1)`. -/
theorem sum_Ico_sub_mul_two (m : ℕ) : (∑ d ∈ Ico 1 m, (m - d)) * 2 = m * (m - 1) := by
  induction m with
  | zero => simp
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    rw [sum_Ico_succ_top (by omega : 1 ≤ n)]
    have hcongr : ∑ d ∈ Ico 1 n, (n + 1 - d) = ∑ d ∈ Ico 1 n, (n - d) + ∑ _d ∈ Ico 1 n, 1 := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun d hd => ?_
      have := (mem_Ico.1 hd).2; omega
    rw [hcongr, sum_const, Nat.card_Ico, smul_eq_mul, mul_one]
    have : n + 1 - n = 1 := by omega
    rw [this]
    have e : (n + 1) * (n + 1 - 1) = n * (n - 1) + 2 * n := by
      obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
      simp only [Nat.add_sub_cancel]; ring
    rw [e, ← ih]; omega

/-- Key Sidon step: `Σ_{b<a, a,b ∈ A} ((b+m)-a) ≤ m(m-1)/2`, stated doubled. -/
theorem sum_posPairs_le {N m : ℕ} {A : Finset ℕ} (h : IsSidonIn N A) :
    (∑ p ∈ posPairs A, ((p.2 + m) - p.1)) * 2 ≤ m * (m - 1) := by
  have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1 - p.2) (posPairs A : Set (ℕ × ℕ)) := by
    rintro ⟨a, b⟩ hp ⟨c, d⟩ hq he
    simp only [posPairs, coe_filter, mem_product, Set.mem_ofPred_eq] at hp hq
    obtain ⟨h1, h2⟩ := h.2.sub_inj hp.1.1 hp.1.2 hq.1.1 hq.1.2 hp.2 hq.2 he
    simp [h1, h2]
  have hrw : ∑ p ∈ posPairs A, ((p.2 + m) - p.1) = ∑ p ∈ posPairs A, (m - (p.1 - p.2)) := by
    refine sum_congr rfl fun p hp => ?_
    simp only [posPairs, mem_filter] at hp; omega
  rw [hrw, ← sum_image (g := fun p : ℕ × ℕ => p.1 - p.2) (f := fun d => m - d) hinj]
  set D := (posPairs A).image fun p : ℕ × ℕ => p.1 - p.2
  have hpos : ∀ d ∈ D, 1 ≤ d := by
    intro d hd
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hd
    simp only [posPairs, mem_filter] at hp; omega
  have hle : ∑ d ∈ D, (m - d) ≤ ∑ d ∈ Ico 1 m, (m - d) := by
    rw [← sum_filter_add_sum_filter_not D (fun d => d < m)]
    have h0 : ∑ d ∈ D.filter (fun d => ¬ d < m), (m - d) = 0 := by
      refine sum_eq_zero fun d hd => ?_
      have := (mem_filter.1 hd).2; omega
    rw [h0, add_zero]
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.zero_le _)
    intro d hd
    have hd' := mem_filter.1 hd
    exact mem_Ico.2 ⟨hpos d hd'.1, hd'.2⟩
  calc (∑ d ∈ D, (m - d)) * 2 ≤ (∑ d ∈ Ico 1 m, (m - d)) * 2 := Nat.mul_le_mul_right 2 hle
    _ = m * (m - 1) := sum_Ico_sub_mul_two m

theorem sum_phi_le {N m : ℕ} {A : Finset ℕ} (h : IsSidonIn N A) :
    ∑ a ∈ A, ∑ b ∈ A, phi m a b ≤ A.card * m + m * (m - 1) := by
  rw [← sum_product' (f := fun a b => phi m a b)]
  rw [← sum_filter_add_sum_filter_not (A ×ˢ A) (fun p : ℕ × ℕ => p.2 < p.1)]
  rw [← sum_filter_add_sum_filter_not ((A ×ˢ A).filter fun p : ℕ × ℕ => ¬ p.2 < p.1)
        (fun p : ℕ × ℕ => p.1 < p.2)]
  -- (i) pairs with b < a
  have h1 : ∑ p ∈ (A ×ˢ A).filter (fun p : ℕ × ℕ => p.2 < p.1), phi m p.1 p.2
      = ∑ p ∈ posPairs A, ((p.2 + m) - p.1) := by
    refine sum_congr rfl fun p hp => ?_
    have := (mem_filter.1 hp).2
    simp only [phi]; rw [min_eq_right this.le, max_eq_left this.le]
  -- (ii) pairs with a < b: swap to (i)
  have h2 : ∑ p ∈ ((A ×ˢ A).filter fun p : ℕ × ℕ => ¬ p.2 < p.1).filter
        (fun p : ℕ × ℕ => p.1 < p.2), phi m p.1 p.2
      = ∑ p ∈ posPairs A, ((p.2 + m) - p.1) := by
    refine sum_nbij' (fun p => (p.2, p.1)) (fun p => (p.2, p.1)) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      simp only [posPairs, Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨hp.1.1.2, hp.1.1.1⟩, hp.2⟩
    · intro p hp
      simp only [posPairs, Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨⟨hp.1.2, hp.1.1⟩, by omega⟩, hp.2⟩
    · intro p _; rfl
    · intro p _; rfl
    · intro p hp
      simp only [Finset.mem_filter] at hp
      have := hp.2
      simp only [phi]; rw [min_eq_left this.le, max_eq_right this.le]
  -- (iii) diagonal
  have h3 : ∑ p ∈ ((A ×ˢ A).filter fun p : ℕ × ℕ => ¬ p.2 < p.1).filter
        (fun p : ℕ × ℕ => ¬ p.1 < p.2), phi m p.1 p.2 ≤ A.card * m := by
    have hsub : ((A ×ˢ A).filter fun p : ℕ × ℕ => ¬ p.2 < p.1).filter
        (fun p : ℕ × ℕ => ¬ p.1 < p.2) = A.diag := by
      ext ⟨x, y⟩; simp only [mem_filter, mem_product, mem_diag]
      constructor
      · rintro ⟨⟨⟨hx, _⟩, h1⟩, h2⟩; exact ⟨hx, by omega⟩
      · rintro ⟨hx, rfl⟩; exact ⟨⟨⟨hx, hx⟩, by omega⟩, by omega⟩
    rw [hsub]
    apply le_of_eq
    calc ∑ p ∈ A.diag, phi m p.1 p.2 = ∑ _p ∈ A.diag, m := by
          refine sum_congr rfl fun p hp => ?_
          rw [mem_diag] at hp; simp [phi, hp.2]
      _ = A.card * m := by rw [sum_const, diag_card, smul_eq_mul]
  rw [h1, h2]
  have := sum_posPairs_le (m := m) h
  omega

theorem sum_win_sq_le {N m : ℕ} {A : Finset ℕ} (h : IsSidonIn N A) :
    ∑ s ∈ range (N + m - 1), win A m s ^ 2 ≤ A.card * m + m * (m - 1) := by
  rw [sum_win_sq_eq]
  refine le_trans (sum_le_sum fun a _ => sum_le_sum fun b _ => ?_) (sum_phi_le h)
  rcases le_total b a with hba | hab
  · refine (card_windows_containing_two_le hba).trans_eq ?_
    simp [phi, min_eq_right hba, max_eq_left hba]
  · have : ((range (N + m - 1)).filter fun s => (a ≤ s + 1 ∧ s + 1 < a + m) ∧ (b ≤ s + 1 ∧ s + 1 < b + m))
        = (range (N + m - 1)).filter fun s => (b ≤ s + 1 ∧ s + 1 < b + m) ∧ (a ≤ s + 1 ∧ s + 1 < a + m) := by
      ext s; simp [and_comm]
    rw [this]
    refine (card_windows_containing_two_le hab).trans_eq ?_
    simp [phi, min_eq_left hab, max_eq_right hab]

/-- **Sliding-window inequality** (exact, in `ℕ`): for a Sidon `A ⊆ [1,N]` and `m ≥ 1`,
`|A|² · m ≤ (N + m - 1) · (|A| + m - 1)`. -/
theorem window_ineq {N m : ℕ} {A : Finset ℕ} (h : IsSidonIn N A) (hm : 1 ≤ m) :
    A.card ^ 2 * m ≤ (N + m - 1) * (A.card + m - 1) := by
  have hcs := sq_sum_le_card_mul_sum_sq (s := range (N + m - 1)) (f := fun s => win A m s)
  rw [sum_win h.1, card_range] at hcs
  have hsq := sum_win_sq_le (m := m) h
  have h2 : (A.card * m) ^ 2 ≤ (N + m - 1) * (A.card * m + m * (m - 1)) :=
    hcs.trans (Nat.mul_le_mul_left _ hsq)
  have e1 : A.card * m + m * (m - 1) = m * (A.card + m - 1) := by
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    rw [Nat.add_sub_cancel, show A.card + (j + 1) - 1 = A.card + j by omega]; ring
  rw [e1] at h2
  have e2 : (A.card * m) ^ 2 = m * (A.card ^ 2 * m) := by ring
  have e3 : (N + m - 1) * (m * (A.card + m - 1)) = m * ((N + m - 1) * (A.card + m - 1)) := by ring
  rw [e2, e3] at h2
  exact Nat.le_of_mul_le_mul_left h2 (by omega)

/-- Real-variable step: if `m ≥ u³`, `m < u³ + 1`, `u ≥ 1`, then any `k` with
`k² m ≤ (u⁴+m-1)(k+m-1)` satisfies `k ≤ u² + u + 1`. -/
theorem real_step {u k m : ℝ} (hu : 1 ≤ u) (hm1 : u ^ 3 ≤ m) (hm2 : m < u ^ 3 + 1)
    (hk0 : 0 ≤ k) (hineq : k ^ 2 * m ≤ (u ^ 4 + m - 1) * (k + m - 1)) :
    k ≤ u ^ 2 + u + 1 := by
  by_contra hcon
  replace hcon := lt_of_not_ge hcon
  set k0 := u ^ 2 + u + 1 with hk0def
  set δ := m - u ^ 3 with hδ
  have hδ0 : 0 ≤ δ := by linarith
  have hδ1 : δ < 1 := by linarith
  have hmδ : m = u ^ 3 + δ := by linarith
  -- value of the quadratic at k0 is positive
  have hf0 : 0 < m * k0 ^ 2 - (u ^ 4 + m - 1) * (k0 + m - 1) := by
    have e : m * k0 ^ 2 - (u ^ 4 + m - 1) * (k0 + m - 1)
        = u ^ 5 + u ^ 4 + (1 + δ) * u ^ 3 + 3 * δ * u ^ 2 + 2 * δ * u + δ
          + (1 - δ) * (u ^ 3 + u ^ 2 + u + δ) := by
      rw [hmδ, hk0def]; ring
    rw [e]
    have hu0 : 0 < u := by linarith
    have : 0 < u ^ 5 := by positivity
    have h1 : 0 ≤ (1 - δ) * (u ^ 3 + u ^ 2 + u + δ) := by
      apply mul_nonneg <;> [linarith; positivity]
    have : 0 ≤ (1 + δ) * u ^ 3 := by positivity
    have : 0 ≤ 3 * δ * u ^ 2 := by positivity
    have : 0 ≤ 2 * δ * u := by positivity
    have : 0 ≤ u ^ 4 := by positivity
    linarith
  -- the quadratic is increasing beyond k0
  have hslope : 0 < m * (k + k0) - (u ^ 4 + m - 1) := by
    have hu3 : 1 ≤ u ^ 3 := one_le_pow₀ hu
    have hmk0 : u ^ 4 ≤ m * k0 := by
      have : u ^ 4 ≤ u ^ 3 * k0 := by
        rw [hk0def]; nlinarith [pow_pos (by linarith : (0:ℝ) < u) 3]
      nlinarith
    have hmk0' : m ≤ m * k0 := by
      have : 1 ≤ k0 := by rw [hk0def]; nlinarith
      nlinarith
    nlinarith
  have hdiff : m * k ^ 2 - (u ^ 4 + m - 1) * (k + m - 1)
      = (m * k0 ^ 2 - (u ^ 4 + m - 1) * (k0 + m - 1))
        + (k - k0) * (m * (k + k0) - (u ^ 4 + m - 1)) := by ring
  have : 0 < (k - k0) * (m * (k + k0) - (u ^ 4 + m - 1)) :=
    mul_pos (by linarith) hslope
  nlinarith

/-- **Erdős–Turán / Lindström upper bound.** Every Sidon set `A ⊆ [1,N]` satisfies
`|A| ≤ √N + N^{1/4} + 1`. -/
theorem card_le_lindstrom {N : ℕ} {A : Finset ℕ} (h : IsSidonIn N A) :
    (A.card : ℝ) ≤ Real.sqrt N + (N : ℝ) ^ ((1 : ℝ) / 4) + 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have : A = ∅ := by
      have := h.1; simpa using this
    subst this; simp only [card_empty, Nat.cast_zero]; positivity
  set u : ℝ := (N : ℝ) ^ ((1 : ℝ) / 4) with hu
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hu1 : 1 ≤ u := Real.one_le_rpow hN1 (by norm_num)
  have hu4 : u ^ 4 = N := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hsqrt : Real.sqrt N = u ^ 2 := by
    rw [← hu4, show u ^ 4 = (u ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  set m : ℕ := ⌈u ^ 3⌉₊ with hm
  have hm1 : u ^ 3 ≤ m := Nat.le_ceil _
  have hm2 : (m : ℝ) < u ^ 3 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hmpos : 1 ≤ m := by
    rw [hm, Nat.one_le_ceil_iff]; positivity
  have hw := window_ineq h hmpos
  have hw' : ((A.card : ℝ)) ^ 2 * m ≤ ((N : ℝ) + m - 1) * ((A.card : ℝ) + m - 1) := by
    have hc : ((A.card ^ 2 * m : ℕ) : ℝ) ≤ (((N + m - 1) * (A.card + m - 1) : ℕ) : ℝ) := by
      exact_mod_cast hw
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at hc
    push_cast at hc
    exact hc
  rw [← hu4] at hw'
  have := real_step hu1 hm1 hm2 (by positivity) hw'
  rw [hsqrt]; linarith

/-- Corollary for `maxSidonSize`. -/
theorem maxSidonSize_le_lindstrom (N : ℕ) :
    (maxSidonSize N : ℝ) ≤ Real.sqrt N + (N : ℝ) ^ ((1 : ℝ) / 4) + 1 := by
  obtain ⟨A, hA, hc⟩ := exists_isSidonIn_card_eq_max N
  rw [← hc]; exact card_le_lindstrom hA

/-! ### Horizon 3, Cycle 1: sharpening the additive constant to `1/2`

The same exact window inequality, with the same choice `m = ⌈N^{3/4}⌉`, already yields the
additive constant `1/2` (the constant of Cilleruelo 2010). With `k₀ = u² + u + 1/2`:
`m k₀² − (u⁴+m−1)(k₀+m−1) = u⁴/2 + 7u³/4 + (1+δ)u² + u + δ(7/4 − δ) − 1/2 > 0`.
Numerically (`scripts/explore.py`, PROOF_LOG Cycle 1) the window inequality cannot do better
than `+1/2 − o(1)` uniformly: `min_m W(N) − (√N + N^{1/4})` reaches `0.4894` at `N = 1867442`. -/

theorem real_step_half {u k m : ℝ} (hu : 1 ≤ u) (hm1 : u ^ 3 ≤ m) (hm2 : m < u ^ 3 + 1)
    (hineq : k ^ 2 * m ≤ (u ^ 4 + m - 1) * (k + m - 1)) :
    k ≤ u ^ 2 + u + 1 / 2 := by
  by_contra hcon
  replace hcon := lt_of_not_ge hcon
  set k0 := u ^ 2 + u + 1 / 2 with hk0def
  set δ := m - u ^ 3 with hδ
  have hδ0 : 0 ≤ δ := by linarith
  have hδ1 : δ < 1 := by linarith
  have hmδ : m = u ^ 3 + δ := by linarith
  have hu0 : 0 < u := by linarith
  have hf0 : 0 < m * k0 ^ 2 - (u ^ 4 + m - 1) * (k0 + m - 1) := by
    have e : m * k0 ^ 2 - (u ^ 4 + m - 1) * (k0 + m - 1)
        = u ^ 4 / 2 + 7 / 4 * u ^ 3 + (1 + δ) * u ^ 2 + u + δ * (7 / 4 - δ) - 1 / 2 := by
      rw [hmδ, hk0def]; ring
    rw [e]
    have h1 : 1 ≤ u ^ 4 := one_le_pow₀ hu
    have h2 : 1 ≤ u ^ 3 := one_le_pow₀ hu
    have h3 : 0 ≤ (1 + δ) * u ^ 2 := by positivity
    have h4 : 0 ≤ δ * (7 / 4 - δ) := mul_nonneg hδ0 (by linarith)
    linarith
  have hslope : 0 < m * (k + k0) - (u ^ 4 + m - 1) := by
    have hk01 : 1 ≤ k0 := by rw [hk0def]; nlinarith
    have hmk0 : u ^ 4 ≤ m * k0 := by
      have : u ^ 4 ≤ u ^ 3 * k0 := by
        rw [hk0def]; nlinarith [pow_pos hu0 3]
      nlinarith
    have hm0 : 0 ≤ m := le_trans (by positivity) hm1
    have hmk0' : m ≤ m * k0 := by nlinarith [mul_le_mul_of_nonneg_left hk01 hm0]
    nlinarith
  have hdiff : m * k ^ 2 - (u ^ 4 + m - 1) * (k + m - 1)
      = (m * k0 ^ 2 - (u ^ 4 + m - 1) * (k0 + m - 1))
        + (k - k0) * (m * (k + k0) - (u ^ 4 + m - 1)) := by ring
  have : 0 < (k - k0) * (m * (k + k0) - (u ^ 4 + m - 1)) :=
    mul_pos (by linarith) hslope
  nlinarith

/-- **Sharpened upper bound** (Cilleruelo's constant, via the Erdős–Turán window inequality):
every Sidon set `A ⊆ [1,N]` satisfies `|A| ≤ √N + N^{1/4} + 1/2`. -/
theorem card_le_sqrt_add_rpow_add_half {N : ℕ} {A : Finset ℕ} (h : IsSidonIn N A) :
    (A.card : ℝ) ≤ Real.sqrt N + (N : ℝ) ^ ((1 : ℝ) / 4) + 1 / 2 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have : A = ∅ := by
      have := h.1; simpa using this
    subst this; simp only [card_empty, Nat.cast_zero]; positivity
  set u : ℝ := (N : ℝ) ^ ((1 : ℝ) / 4) with hu
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hu1 : 1 ≤ u := Real.one_le_rpow hN1 (by norm_num)
  have hu4 : u ^ 4 = N := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hsqrt : Real.sqrt N = u ^ 2 := by
    rw [← hu4, show u ^ 4 = (u ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  set m : ℕ := ⌈u ^ 3⌉₊ with hm
  have hm1 : u ^ 3 ≤ m := Nat.le_ceil _
  have hm2 : (m : ℝ) < u ^ 3 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hmpos : 1 ≤ m := by
    rw [hm, Nat.one_le_ceil_iff]; positivity
  have hw := window_ineq h hmpos
  have hw' : ((A.card : ℝ)) ^ 2 * m ≤ ((N : ℝ) + m - 1) * ((A.card : ℝ) + m - 1) := by
    have hc : ((A.card ^ 2 * m : ℕ) : ℝ) ≤ (((N + m - 1) * (A.card + m - 1) : ℕ) : ℝ) := by
      exact_mod_cast hw
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at hc
    push_cast at hc
    exact hc
  rw [← hu4] at hw'
  have := real_step_half hu1 hm1 hm2 hw'
  rw [hsqrt]; linarith

theorem maxSidonSize_le_sqrt_add_rpow_add_half (N : ℕ) :
    (maxSidonSize N : ℝ) ≤ Real.sqrt N + (N : ℝ) ^ ((1 : ℝ) / 4) + 1 / 2 := by
  obtain ⟨A, hA, hc⟩ := exists_isSidonIn_card_eq_max N
  rw [← hc]; exact card_le_sqrt_add_rpow_add_half hA

end Erdos30
