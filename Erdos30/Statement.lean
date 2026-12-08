import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Interval
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Locked Statement — Erdős Problem #30 (Sidon Sets)

IMMUTABLE ANCHOR FILE: Do not weaken `IsSidon`, `IsSidonIn`, `maxSidonSize`, or
`Erdos30Conjecture`. Build all proofs, lemmas, constructions, and partial milestones
in separate files under `Erdos30/` that import this file.
-/

namespace Erdos30

/-- A finite set of natural numbers is a Sidon set if all unordered pairwise sums are distinct. -/
def IsSidon (A : Finset ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
    a + b = c + d → (a = c ∧ b = d) ∨ (a = d ∧ b = c)

/-- `A` is a Sidon subset of `{1, ..., N}`. -/
def IsSidonIn (N : ℕ) (A : Finset ℕ) : Prop :=
  A ⊆ Finset.Icc 1 N ∧ IsSidon A

/-- `maxSidonSize N` is the maximum cardinality of a Sidon subset of `{1, ..., N}`. -/
noncomputable def maxSidonSize (N : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ A : Finset ℕ, IsSidonIn N A ∧ A.card = k}

/-- Erdős Problem #30 (OPEN, $1000 prize): `h(N) ≤ √N + O_ε(N^ε)` for every `ε > 0`. -/
def Erdos30Conjecture : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
    (maxSidonSize N : ℝ) ≤ Real.sqrt (N : ℝ) + C * (N : ℝ) ^ ε

end Erdos30
