import Erdos30.Basic

/-!
# Horizon 1 — Exact small values of `maxSidonSize`

Upper bounds are certified by the Lean *kernel* (`decide +kernel`, which produces an ordinary
proof term checked by the kernel; no compiled code / `Lean.ofReduceBool` is involved): every
`(k+1)`-element subset of `[1,N]` is enumerated via `Finset.powersetCard` and shown non-Sidon.
Lower bounds are explicit witnesses (Golomb rulers).

| N | 1 | 2 | 3 | 4 | 6 | 7 | 11 | 12 |
|---|---|---|---|---|---|---|---|---|
| h(N) | 1 | 2 | 2 | 3 | 3 | 4 | 4 | 5 |
-/

namespace Erdos30

open Finset

/-- Decidability of `IsSidon` (bounded quantifiers over a `Finset`). -/
instance decIsSidon : DecidablePred IsSidon := fun A => by unfold IsSidon; infer_instance

/-- Reduction of an upper bound on `maxSidonSize` to a finite check over `(k+1)`-subsets. -/
theorem maxSidonSize_le_of_forall_powersetCard {N k : ℕ}
    (h : ∀ B ∈ (Icc 1 N).powersetCard (k + 1), ¬ IsSidon B) : maxSidonSize N ≤ k := by
  refine maxSidonSize_le fun A hA => ?_
  by_contra hlt
  replace hlt := lt_of_not_ge hlt
  obtain ⟨B, hBA, hBc⟩ := Finset.exists_subset_card_eq (show k + 1 ≤ A.card by omega)
  exact h B (mem_powersetCard.2 ⟨hBA.trans hA.1, hBc⟩) (hA.2.subset hBA)

/-- Lower bound from a witness. -/
theorem le_maxSidonSize_of_witness {N : ℕ} (A : Finset ℕ) (hA : IsSidonIn N A) :
    A.card ≤ maxSidonSize N := le_maxSidonSize hA

theorem maxSidonSize_one : maxSidonSize 1 = 1 := by
  apply le_antisymm
  · exact maxSidonSize_le_self 1
  · simpa using le_maxSidonSize (N := 1) (A := {1}) ⟨by decide, isSidon_singleton 1⟩

theorem maxSidonSize_two : maxSidonSize 2 = 2 := by
  apply le_antisymm
  · exact maxSidonSize_le_self 2
  · simpa using le_maxSidonSize (N := 2) (A := {1, 2}) ⟨by decide, isSidon_pair 1 2⟩

theorem maxSidonSize_three : maxSidonSize 3 = 2 := by
  apply le_antisymm
  · apply maxSidonSize_le_of_forall_powersetCard; decide +kernel
  · simpa using le_maxSidonSize (N := 3) (A := {1, 2}) ⟨by decide, isSidon_pair 1 2⟩

theorem maxSidonSize_four : maxSidonSize 4 = 3 := by
  apply le_antisymm
  · exact maxSidonSize_le_of_forall_powersetCard (by decide +kernel)
  · have h : IsSidonIn 4 {1, 2, 4} := ⟨by decide, by decide +kernel⟩
    simpa using le_maxSidonSize h

theorem maxSidonSize_six : maxSidonSize 6 = 3 := by
  apply le_antisymm
  · exact maxSidonSize_le_of_forall_powersetCard (by decide +kernel)
  · have h : IsSidonIn 6 {1, 2, 4} := ⟨by decide, by decide +kernel⟩
    simpa using le_maxSidonSize h

theorem maxSidonSize_seven : maxSidonSize 7 = 4 := by
  apply le_antisymm
  · exact maxSidonSize_le_of_forall_powersetCard (by decide +kernel)
  · simpa using le_maxSidonSize isSidonIn_1_2_5_7

set_option maxRecDepth 100000 in
theorem maxSidonSize_eleven : maxSidonSize 11 = 4 := by
  apply le_antisymm
  · exact maxSidonSize_le_of_forall_powersetCard (by decide +kernel)
  · exact (four_le_maxSidonSize_seven).trans (maxSidonSize_mono (by norm_num))

set_option maxRecDepth 100000 in
theorem maxSidonSize_twelve : maxSidonSize 12 = 5 := by
  apply le_antisymm
  · exact maxSidonSize_le_of_forall_powersetCard (by decide +kernel)
  · have h : IsSidonIn 12 {1, 2, 5, 10, 12} := ⟨by decide, by decide +kernel⟩
    simpa using le_maxSidonSize h

end Erdos30
