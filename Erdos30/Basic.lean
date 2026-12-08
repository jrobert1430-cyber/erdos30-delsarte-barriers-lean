import Erdos30.Statement
import Mathlib

/-!
# Horizon 1 — Basic API for `maxSidonSize`, elementary counting bound, non-vacuity

* `card_le_of_isSidonIn`, `bddAbove_sizes`, `exists_isSidonIn_card_eq_max` — the `sSup` in
  `maxSidonSize` is a genuine maximum (bounded, nonempty set of naturals).
* `le_maxSidonSize`, `maxSidonSize_le` — the two-sided characterisation.
* `IsSidon.sub_inj` — off-diagonal differences are injective.
* `card_mul_card_sub_one_le` — `|A|(|A|-1) ≤ 2(N-1)` for every Sidon `A ⊆ [1,N]`.
* non-vacuity witnesses and a sharpness counterexample.
-/

namespace Erdos30

open Finset

/-! ### Attainability of `maxSidonSize` -/

theorem card_le_of_isSidonIn {N : ℕ} {A : Finset ℕ} (h : IsSidonIn N A) : A.card ≤ N := by
  simpa using Finset.card_le_card h.1

theorem isSidonIn_empty (N : ℕ) : IsSidonIn N ∅ :=
  ⟨Finset.empty_subset _, by intro a ha; simp at ha⟩

theorem bddAbove_sizes (N : ℕ) :
    BddAbove {k : ℕ | ∃ A : Finset ℕ, IsSidonIn N A ∧ A.card = k} :=
  ⟨N, by rintro k ⟨A, hA, rfl⟩; exact card_le_of_isSidonIn hA⟩

theorem sizes_nonempty (N : ℕ) :
    {k : ℕ | ∃ A : Finset ℕ, IsSidonIn N A ∧ A.card = k}.Nonempty :=
  ⟨0, ∅, isSidonIn_empty N, rfl⟩

/-- Attainment: some Sidon subset of `[1,N]` has exactly `maxSidonSize N` elements. -/
theorem exists_isSidonIn_card_eq_max (N : ℕ) :
    ∃ A : Finset ℕ, IsSidonIn N A ∧ A.card = maxSidonSize N :=
  Nat.sSup_mem (sizes_nonempty N) (bddAbove_sizes N)

theorem le_maxSidonSize {N : ℕ} {A : Finset ℕ} (h : IsSidonIn N A) :
    A.card ≤ maxSidonSize N :=
  le_csSup (bddAbove_sizes N) ⟨A, h, rfl⟩

theorem maxSidonSize_le {N k : ℕ} (h : ∀ A : Finset ℕ, IsSidonIn N A → A.card ≤ k) :
    maxSidonSize N ≤ k := by
  obtain ⟨A, hA, hc⟩ := exists_isSidonIn_card_eq_max N
  rw [← hc]; exact h A hA

theorem maxSidonSize_le_self (N : ℕ) : maxSidonSize N ≤ N :=
  maxSidonSize_le fun _ h => card_le_of_isSidonIn h

/-- `maxSidonSize` is monotone in `N`. -/
theorem maxSidonSize_mono {N M : ℕ} (hNM : N ≤ M) : maxSidonSize N ≤ maxSidonSize M := by
  obtain ⟨A, hA, hc⟩ := exists_isSidonIn_card_eq_max N
  rw [← hc]
  refine le_maxSidonSize ⟨hA.1.trans ?_, hA.2⟩
  exact Finset.Icc_subset_Icc le_rfl hNM

/-! ### Structural lemmas about Sidon sets -/

theorem IsSidon.subset {A B : Finset ℕ} (hB : IsSidon B) (hAB : A ⊆ B) : IsSidon A :=
  fun a ha b hb c hc d hd h => hB a (hAB ha) b (hAB hb) c (hAB hc) d (hAB hd) h

theorem isSidon_empty : IsSidon ∅ := by intro a ha; simp at ha

theorem isSidon_singleton (x : ℕ) : IsSidon {x} := by
  intro a ha b hb c hc d hd _
  simp only [Finset.mem_singleton] at ha hb hc hd
  subst ha hb hc hd; simp

theorem isSidon_pair (x y : ℕ) : IsSidon {x, y} := by
  intro a ha b hb c hc d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc hd
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
    rcases hd with rfl | rfl <;> omega

/-- Differences of a Sidon set are injective off the diagonal (stated additively in `ℕ`). -/
theorem IsSidon.sub_inj {A : Finset ℕ} (hA : IsSidon A) {a b c d : ℕ}
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A) (hab : b < a) (hcd : d < c)
    (h : a - b = c - d) : a = c ∧ b = d := by
  have h' : a + d = c + b := by omega
  rcases hA a ha d hd c hc b hb h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨h1, h2.symm⟩
  · omega

/-! ### Elementary counting bound `|A|(|A|-1) ≤ 2(N-1)` -/

/-- The ordered pairs `(a,b) ∈ A×A` with `b < a`. -/
def posPairs (A : Finset ℕ) : Finset (ℕ × ℕ) := (A ×ˢ A).filter fun p => p.2 < p.1

theorem card_posPairs_mul_two (A : Finset ℕ) :
    (posPairs A).card * 2 = A.card * (A.card - 1) := by
  classical
  -- `A ×ˢ A` = diagonal ∪ (b<a) ∪ (a<b), and swapping exchanges the last two.
  have hswap : ((A ×ˢ A).filter fun p => p.1 < p.2).card = (posPairs A).card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp; simp only [posPairs, Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
    · intro p _ q _ h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
    · intro q hq; simp only [posPairs, Finset.mem_filter, Finset.mem_product] at hq
      exact ⟨(q.2, q.1), by simp [Finset.mem_filter, hq.1.1, hq.1.2, hq.2], rfl⟩
  have hoff : (A.offDiag).card = A.card * A.card - A.card := Finset.offDiag_card A
  have hsplit : A.offDiag = posPairs A ∪ (A ×ˢ A).filter (fun p => p.1 < p.2) := by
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
  rw [hsplit, Finset.card_union_of_disjoint hdisj, hswap] at hoff
  rw [Nat.mul_sub, mul_one]
  omega

/-- Elementary counting bound: a Sidon subset of `[1,N]` has `|A|(|A|-1) ≤ 2(N-1)`. -/
theorem card_mul_card_sub_one_le {N : ℕ} {A : Finset ℕ} (h : IsSidonIn N A) :
    A.card * (A.card - 1) ≤ 2 * (N - 1) := by
  have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1 - p.2) (posPairs A : Set (ℕ × ℕ)) := by
    rintro ⟨a, b⟩ hp ⟨c, d⟩ hq he
    simp only [posPairs, Finset.coe_filter, Finset.mem_product, Set.mem_ofPred_eq] at hp hq
    obtain ⟨h1, h2⟩ := h.2.sub_inj hp.1.1 hp.1.2 hq.1.1 hq.1.2 hp.2 hq.2 he
    simp [h1, h2]
  have hmaps : ∀ p ∈ posPairs A, p.1 - p.2 ∈ Finset.Icc 1 (N - 1) := by
    rintro ⟨a, b⟩ hp
    simp only [posPairs, Finset.mem_filter, Finset.mem_product] at hp
    have ha := Finset.mem_Icc.1 (h.1 hp.1.1)
    have hb := Finset.mem_Icc.1 (h.1 hp.1.2)
    simp only [Finset.mem_Icc]; omega
  have hle := Finset.card_le_card_of_injOn _ hmaps hinj
  simp only [Nat.card_Icc] at hle
  have := card_posPairs_mul_two A
  omega

/-- Corollary in real form: `|A| ≤ √(2N) + 1`. -/
theorem card_le_sqrt_two_mul_add_one {N : ℕ} {A : Finset ℕ} (h : IsSidonIn N A) :
    (A.card : ℝ) ≤ Real.sqrt (2 * N) + 1 := by
  have hc := card_mul_card_sub_one_le h
  rcases Nat.eq_zero_or_pos A.card with h0 | hpos
  · rw [h0]; positivity
  have hk : ((A.card : ℝ) - 1) ^ 2 ≤ 2 * N := by
    have : ((A.card - 1 : ℕ) : ℝ) = (A.card : ℝ) - 1 := by
      rw [Nat.cast_sub hpos]; simp
    have hc' : ((A.card * (A.card - 1) : ℕ) : ℝ) ≤ ((2 * (N - 1) : ℕ) : ℝ) := by
      exact_mod_cast hc
    push_cast [Nat.cast_sub hpos] at hc'
    have hN : ((N - 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le N 1
    nlinarith [hN]
  have := Real.sqrt_le_sqrt hk
  rw [Real.sqrt_sq (by have : (1 : ℝ) ≤ A.card := by exact_mod_cast hpos
                       linarith)] at this
  linarith

/-! ### Non-vacuity witnesses -/

theorem isSidonIn_1_2_5_7 : IsSidonIn 7 {1, 2, 5, 7} := by
  refine ⟨by decide, ?_⟩
  unfold IsSidon; decide

/-- An optimal 6-mark Golomb ruler `{0,1,4,10,12,17}` (length 17), shifted to start at 1. -/
theorem isSidonIn_six : IsSidonIn 18 {1, 2, 5, 11, 13, 18} := by
  refine ⟨by decide, ?_⟩
  unfold IsSidon; decide

theorem four_le_maxSidonSize_seven : 4 ≤ maxSidonSize 7 := by
  have := le_maxSidonSize isSidonIn_1_2_5_7
  simpa using this

/-! ### Sharpness: dropping `IsSidon` breaks the bound -/

/-- `{1,2,3}` is not Sidon (`1+3 = 2+2`). -/
theorem not_isSidon_Icc_one_three : ¬ IsSidon (Finset.Icc 1 3) := by
  intro h
  have := h 1 (by decide) 3 (by decide) 2 (by decide) 2 (by decide) rfl
  omega

/-- For `N ≥ 3`, the full interval is not Sidon. -/
theorem not_isSidon_Icc {N : ℕ} (hN : 3 ≤ N) : ¬ IsSidon (Finset.Icc 1 N) := fun h =>
  not_isSidon_Icc_one_three (h.subset (Finset.Icc_subset_Icc le_rfl hN))

/-- Without the Sidon hypothesis the counting bound fails: `[1,N]` has `N(N-1) > 2(N-1)`
for `N ≥ 3`. So the Sidon hypothesis in `card_mul_card_sub_one_le` is essential. -/
theorem counting_bound_fails_without_sidon {N : ℕ} (hN : 3 ≤ N) :
    (Finset.Icc 1 N) ⊆ Finset.Icc 1 N ∧
      ¬ ((Finset.Icc 1 N).card * ((Finset.Icc 1 N).card - 1) ≤ 2 * (N - 1)) := by
  refine ⟨subset_rfl, ?_⟩
  simp only [Nat.card_Icc, Nat.add_sub_cancel]
  intro h
  have : 2 * (N - 1) < N * (N - 1) := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  omega

end Erdos30
