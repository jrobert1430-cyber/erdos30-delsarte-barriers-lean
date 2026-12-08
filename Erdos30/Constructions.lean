import Erdos30.Basic

/-!
# Horizon 2 — Erdős–Turán modular-parabola construction

For a prime `p`, the set `{ 2 p i + (i² mod p) + 1 : 0 ≤ i < p }` is a Sidon subset of
`[1, 2p²]` of size `p`. Hence `p ≤ maxSidonSize (2 p²)` for every prime `p`.

Proof of the Sidon property: the "residue part" `(i² mod p) + (j² mod p)` is `< 2p`, so
`a_i + a_j` determines `i + j` and `i² + j² (mod p)`. Writing `s = i+j = k+l`,
`2(i-k)(i-l) = (i²+j²) − (k²+l²)`, so `p ∣ 2(i-k)(i-l)`; for odd `p` this forces
`i ≡ k` or `i ≡ l (mod p)`, i.e. equality because all indices are `< p`.
-/

namespace Erdos30

open Finset

/-- The `i`-th element of the Erdős–Turán parabola set (shifted by `+1` to live in `[1, 2p²]`). -/
def etElem (p i : ℕ) : ℕ := 2 * p * i + i ^ 2 % p + 1

/-- The Erdős–Turán set for modulus `p`. -/
def etSet (p : ℕ) : Finset ℕ := (range p).image (etElem p)

theorem etElem_div {p i : ℕ} (hp : 0 < p) : etElem p i / (2 * p) = i := by
  unfold etElem
  have h1 : i ^ 2 % p + 1 < 2 * p := by have := Nat.mod_lt (i ^ 2) hp; omega
  rw [show 2 * p * i + i ^ 2 % p + 1 = (i ^ 2 % p + 1) + 2 * p * i by ring,
    Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt h1, zero_add]

theorem etElem_injective {p : ℕ} (hp : 0 < p) : Function.Injective (etElem p) := by
  intro i j h
  rw [← etElem_div (i := i) hp, ← etElem_div (i := j) hp, h]

theorem card_etSet {p : ℕ} (hp : 0 < p) : (etSet p).card = p := by
  unfold etSet
  rw [card_image_of_injective _ (etElem_injective hp), card_range]

theorem etElem_mem_Icc {p i : ℕ} (hi : i < p) : etElem p i ∈ Icc 1 (2 * p ^ 2) := by
  have hp : 0 < p := by omega
  unfold etElem
  have hm := Nat.mod_lt (i ^ 2) hp
  have h2 : 2 * p * i + p ≤ 2 * p ^ 2 := by
    have : 2 * p * (i + 1) ≤ 2 * p * p := Nat.mul_le_mul_left _ hi
    nlinarith
  rw [mem_Icc]; constructor <;> omega

theorem etSet_subset (p : ℕ) : etSet p ⊆ Icc 1 (2 * p ^ 2) := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
  exact etElem_mem_Icc (mem_range.1 hi)

/-- Index-level collision lemma: for an odd prime `p`, equal sums force equal index pairs. -/
theorem etElem_collision {p i j k l : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hi : i < p) (_hj : j < p) (hk : k < p) (hl : l < p)
    (h : etElem p i + etElem p j = etElem p k + etElem p l) :
    (i = k ∧ j = l) ∨ (i = l ∧ j = k) := by
  have hp0 : 0 < p := hp.pos
  unfold etElem at h
  have hri := Nat.mod_lt (i ^ 2) hp0
  have hrj := Nat.mod_lt (j ^ 2) hp0
  have hrk := Nat.mod_lt (k ^ 2) hp0
  have hrl := Nat.mod_lt (l ^ 2) hp0
  have hri' : i ^ 2 % p + 1 ≤ p := hri
  have hrj' : j ^ 2 % p + 1 ≤ p := hrj
  have hrk' : k ^ 2 % p + 1 ≤ p := hrk
  have hrl' : l ^ 2 % p + 1 ≤ p := hrl
  have hb1 : i ^ 2 % p + j ^ 2 % p < 2 * p := by linarith
  have hb2 : k ^ 2 % p + l ^ 2 % p < 2 * p := by linarith
  have h' : 2 * p * i + i ^ 2 % p + (2 * p * j + j ^ 2 % p)
      = 2 * p * k + k ^ 2 % p + (2 * p * l + l ^ 2 % p) := by omega
  have h2p : 0 < 2 * p := by linarith
  -- Step 1: the index sums agree.
  have hsum : i + j = k + l := by
    have e1 : (2 * p * i + i ^ 2 % p + (2 * p * j + j ^ 2 % p)) / (2 * p) = i + j := by
      rw [show 2 * p * i + i ^ 2 % p + (2 * p * j + j ^ 2 % p)
          = (i ^ 2 % p + j ^ 2 % p) + 2 * p * (i + j) by ring,
        Nat.add_mul_div_left _ _ h2p,
        Nat.div_eq_of_lt hb1, zero_add]
    have e2 : (2 * p * k + k ^ 2 % p + (2 * p * l + l ^ 2 % p)) / (2 * p) = k + l := by
      rw [show 2 * p * k + k ^ 2 % p + (2 * p * l + l ^ 2 % p)
          = (k ^ 2 % p + l ^ 2 % p) + 2 * p * (k + l) by ring,
        Nat.add_mul_div_left _ _ h2p,
        Nat.div_eq_of_lt hb2, zero_add]
    rw [← e1, ← e2, h']
  -- Step 2: the residue sums agree.
  have hres : i ^ 2 % p + j ^ 2 % p = k ^ 2 % p + l ^ 2 % p := by
    have : 2 * p * i + 2 * p * j = 2 * p * k + 2 * p * l := by
      rw [← mul_add, ← mul_add, hsum]
    omega
  -- Step 3: `i² + j² ≡ k² + l² (mod p)` as an integer divisibility.
  have hmod : (i ^ 2 + j ^ 2) % p = (k ^ 2 + l ^ 2) % p := by
    rw [Nat.add_mod, hres, ← Nat.add_mod]
  have hdvd : (p : ℤ) ∣ ((i : ℤ) ^ 2 + (j : ℤ) ^ 2) - ((k : ℤ) ^ 2 + (l : ℤ) ^ 2) := by
    have := (Nat.ModEq.dvd hmod.symm)
    push_cast at this
    exact this
  -- Step 4: `2(i-k)(i-l) = (i²+j²) − (k²+l²)` using `i+j = k+l`.
  have hsumZ : (i : ℤ) + j = k + l := by exact_mod_cast hsum
  have hj' : (j : ℤ) = k + l - i := by linarith
  have hid : 2 * (((i : ℤ) - k) * ((i : ℤ) - l))
      = ((i : ℤ) ^ 2 + (j : ℤ) ^ 2) - ((k : ℤ) ^ 2 + (l : ℤ) ^ 2) := by
    rw [hj']; ring
  rw [← hid] at hdvd
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  rcases hpZ.dvd_or_dvd hdvd with h2 | h2
  · exfalso
    have : p ∣ 2 := by exact_mod_cast h2
    have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 this
    exact hp2 this
  have habs : ∀ x y : ℕ, x < p → y < p → (p : ℤ) ∣ (x : ℤ) - y → x = y := by
    intro x y hx hy hd
    have : (x : ℤ) - y = 0 := by
      apply Int.eq_zero_of_abs_lt_dvd hd
      rw [abs_lt]; constructor <;> omega
    omega
  rcases hpZ.dvd_or_dvd h2 with h3 | h3
  · left; have := habs i k hi hk h3; omega
  · right; have := habs i l hi hl h3; omega

theorem etSet_isSidon {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : IsSidon (etSet p) := by
  intro a ha b hb c hc d hd h
  obtain ⟨i, hi, rfl⟩ := mem_image.1 ha
  obtain ⟨j, hj, rfl⟩ := mem_image.1 hb
  obtain ⟨k, hk, rfl⟩ := mem_image.1 hc
  obtain ⟨l, hl, rfl⟩ := mem_image.1 hd
  rcases etElem_collision hp hp2 (mem_range.1 hi) (mem_range.1 hj) (mem_range.1 hk)
      (mem_range.1 hl) h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

theorem etSet_isSidonIn {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    IsSidonIn (2 * p ^ 2) (etSet p) :=
  ⟨etSet_subset p, etSet_isSidon hp hp2⟩

/-- **Erdős–Turán lower bound.** For every prime `p`, `p ≤ maxSidonSize (2 p²)`. -/
theorem prime_le_maxSidonSize {p : ℕ} (hp : p.Prime) : p ≤ maxSidonSize (2 * p ^ 2) := by
  by_cases hp2 : p = 2
  · subst hp2
    have h : IsSidonIn (2 * 2 ^ 2) {1, 2} := ⟨by decide, isSidon_pair 1 2⟩
    simpa using le_maxSidonSize h
  · have := le_maxSidonSize (etSet_isSidonIn hp hp2)
    rwa [card_etSet hp.pos] at this

end Erdos30
