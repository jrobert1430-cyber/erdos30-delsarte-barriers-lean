import Erdos30.Basic

/-!
# Horizon 3, Cycle 2 — Ruzsa's construction: `h(p(p-1)) ≥ p - 1`

For a prime `p` and a generator `g` of `(ZMod p)ˣ`, Ruzsa (1993) considers the residues
`y_i (mod p(p-1))`, `0 ≤ i < p-1`, with `y_i ≡ g^i (mod p)` and `y_i ≡ i (mod p-1)`.
These form a Sidon set modulo `p(p-1)`, hence (as integers in `[0, p(p-1))`) a Sidon set in the
ordinary sense. Shifting by one gives a Sidon subset of `[1, p(p-1)]` of size `p-1`.

Consequently `h(N) ≥ √N - 1/2` along `N = p(p-1)`: together with
`card_le_sqrt_add_rpow_add_half` this pins `h(N) = √N + O(N^{1/4})` on that sequence, so the
main term `√N` of Erdős #30 is sharp. (The open part is the error term.)

We avoid the Chinese remainder theorem by the explicit formula
`y_i = ρ_i + p · ((i + p(p-1) − ρ_i) mod (p-1))`, `ρ_i = (r^i mod p)`, where `r = g.val`.
-/

namespace Erdos30

open Finset

/-- `ρ_i + p·t_i` with `ρ_i = r^i mod p`, `t_i = (i + p(p-1) − ρ_i) mod (p-1)`. -/
def ruzsaY (p r i : ℕ) : ℕ := r ^ i % p + p * ((i + p * (p - 1) - r ^ i % p) % (p - 1))

/-- The Ruzsa set, shifted into `[1, p(p-1)]`. -/
def ruzsaSet (p r : ℕ) : Finset ℕ := (range (p - 1)).image fun i => ruzsaY p r i + 1

section

variable {p : ℕ} [hp : Fact p.Prime]

theorem ruzsaY_lt {r i : ℕ} (hp3 : 3 ≤ p) : ruzsaY p r i < p * (p - 1) := by
  unfold ruzsaY
  have h1 : r ^ i % p < p := Nat.mod_lt _ hp.out.pos
  have h2 : (i + p * (p - 1) - r ^ i % p) % (p - 1) < p - 1 := Nat.mod_lt _ (by omega)
  have h3 : p * ((i + p * (p - 1) - r ^ i % p) % (p - 1)) ≤ p * (p - 2) :=
    Nat.mul_le_mul_left _ (by omega)
  have h4 : p * (p - 2) + p = p * (p - 1) := by
    rw [← Nat.mul_succ]; congr 1; omega
  omega

/-- `y_i ≡ r^i (mod p)`, stated in `ZMod p`. -/
theorem ruzsaY_cast_p (r i : ℕ) : (ruzsaY p r i : ZMod p) = (r : ZMod p) ^ i := by
  unfold ruzsaY
  push_cast
  rw [ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_mod, Nat.cast_pow]

/-- `y_i ≡ i (mod p-1)`, stated in `ZMod (p-1)`. -/
theorem ruzsaY_cast_pm1 (hp3 : 3 ≤ p) (r i : ℕ) :
    (ruzsaY p r i : ZMod (p - 1)) = (i : ZMod (p - 1)) := by
  unfold ruzsaY
  have hρ : r ^ i % p ≤ i + p * (p - 1) := by
    have h1 : r ^ i % p < p := Nat.mod_lt _ hp.out.pos
    have : p ≤ p * (p - 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hp1 : ((p : ℕ) : ZMod (p - 1)) = 1 := by
    have : p = (p - 1) + 1 := by omega
    rw [this, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]
  push_cast
  rw [ZMod.natCast_mod, Nat.cast_sub hρ]
  push_cast
  rw [ZMod.natCast_self, hp1]
  ring

end

/-- Existence of a primitive root, packaged for our use. -/
theorem exists_primitive_root (p : ℕ) [hp : Fact p.Prime] :
    ∃ g : (ZMod p)ˣ, orderOf g = p - 1 := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  refine ⟨g, ?_⟩
  rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]

section

variable {p : ℕ} [hp : Fact p.Prime]

theorem eq_of_pow_eq {g : (ZMod p)ˣ} (hg : orderOf g = p - 1) {i k : ℕ}
    (hi : i < p - 1) (hk : k < p - 1) (h : g ^ i = g ^ k) : i = k := by
  rw [pow_eq_pow_iff_modEq, hg] at h
  unfold Nat.ModEq at h
  rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hk] at h

/-- Core collision lemma for the Ruzsa set. -/
theorem ruzsa_collision (hp3 : 3 ≤ p) {g : (ZMod p)ˣ} (hg : orderOf g = p - 1)
    {i j k l : ℕ} (hi : i < p - 1) (hj : j < p - 1) (hk : k < p - 1) (hl : l < p - 1)
    (h : ruzsaY p (g : ZMod p).val i + ruzsaY p (g : ZMod p).val j
      = ruzsaY p (g : ZMod p).val k + ruzsaY p (g : ZMod p).val l) :
    (i = k ∧ j = l) ∨ (i = l ∧ j = k) := by
  set r := (g : ZMod p).val with hr
  have hrg : (r : ZMod p) = (g : ZMod p) := ZMod.natCast_zmod_val _
  -- mod p - 1 : i + j ≡ k + l
  have hm : ((i + j : ℕ) : ZMod (p - 1)) = ((k + l : ℕ) : ZMod (p - 1)) := by
    have := congrArg (fun x : ℕ => (x : ZMod (p - 1))) h
    simp only [Nat.cast_add, ruzsaY_cast_pm1 hp3] at this
    push_cast; exact this
  rw [ZMod.natCast_eq_natCast_iff'] at hm
  have hprod : g ^ (i + j) = g ^ (k + l) := by
    rw [pow_eq_pow_iff_modEq, hg]; exact hm
  -- mod p : g^i + g^j = g^k + g^l in ZMod p
  have hs : (g : ZMod p) ^ i + (g : ZMod p) ^ j = (g : ZMod p) ^ k + (g : ZMod p) ^ l := by
    have := congrArg (fun x : ℕ => (x : ZMod p)) h
    simp only [Nat.cast_add, ruzsaY_cast_p, hrg] at this
    exact this
  have hprod' : (g : ZMod p) ^ i * (g : ZMod p) ^ j = (g : ZMod p) ^ k * (g : ZMod p) ^ l := by
    rw [← pow_add, ← pow_add, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, hprod]
  -- (G^i - G^k)(G^i - G^l) = 0
  have hzero : ((g : ZMod p) ^ i - (g : ZMod p) ^ k) * ((g : ZMod p) ^ i - (g : ZMod p) ^ l)
      = 0 := by
    have e : ((g : ZMod p) ^ i - (g : ZMod p) ^ k) * ((g : ZMod p) ^ i - (g : ZMod p) ^ l)
        = (g : ZMod p) ^ i * ((g : ZMod p) ^ i + (g : ZMod p) ^ j
            - ((g : ZMod p) ^ k + (g : ZMod p) ^ l))
          - ((g : ZMod p) ^ i * (g : ZMod p) ^ j - (g : ZMod p) ^ k * (g : ZMod p) ^ l) := by
      ring
    rw [e, hs, hprod']; ring
  have uinj : ∀ a b : ℕ, a < p - 1 → b < p - 1 → (g : ZMod p) ^ a = (g : ZMod p) ^ b → a = b := by
    intro a b ha hb hab
    apply eq_of_pow_eq hg ha hb
    apply Units.ext
    simpa [Units.val_pow_eq_pow_val] using hab
  rcases mul_eq_zero.1 hzero with h1 | h1
  · have hik := uinj i k hi hk (sub_eq_zero.1 h1)
    subst hik
    have : (g : ZMod p) ^ j = (g : ZMod p) ^ l := add_left_cancel hs
    exact Or.inl ⟨rfl, uinj j l hj hl this⟩
  · have hil := uinj i l hi hl (sub_eq_zero.1 h1)
    subst hil
    have : (g : ZMod p) ^ j = (g : ZMod p) ^ k := by
      have := hs; rw [add_comm ((g : ZMod p) ^ k)] at this; exact add_left_cancel this
    exact Or.inr ⟨rfl, uinj j k hj hk this⟩

theorem ruzsaY_injOn (hp3 : 3 ≤ p) (r : ℕ) :
    Set.InjOn (fun i => ruzsaY p r i + 1) (range (p - 1) : Set ℕ) := by
  intro i hi k hk h
  simp only [coe_range, Set.mem_Iio] at hi hk
  have h' : ruzsaY p r i = ruzsaY p r k := by simpa using h
  have := congrArg (fun x : ℕ => (x : ZMod (p - 1))) h'
  simp only [ruzsaY_cast_pm1 hp3] at this
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hk] at this
  exact this

theorem ruzsaSet_isSidonIn (hp3 : 3 ≤ p) {g : (ZMod p)ˣ} (hg : orderOf g = p - 1) :
    IsSidonIn (p * (p - 1)) (ruzsaSet p (g : ZMod p).val) := by
  refine ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨i, _, rfl⟩ := mem_image.1 hx
    have := ruzsaY_lt (p := p) (r := (g : ZMod p).val) (i := i) hp3
    rw [mem_Icc]; omega
  · intro a ha b hb c hc d hd habcd
    obtain ⟨i, hi, rfl⟩ := mem_image.1 ha
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hb
    obtain ⟨k, hk, rfl⟩ := mem_image.1 hc
    obtain ⟨l, hl, rfl⟩ := mem_image.1 hd
    have h' : ruzsaY p (g : ZMod p).val i + ruzsaY p (g : ZMod p).val j
        = ruzsaY p (g : ZMod p).val k + ruzsaY p (g : ZMod p).val l := by omega
    rcases ruzsa_collision hp3 hg (mem_range.1 hi) (mem_range.1 hj) (mem_range.1 hk)
        (mem_range.1 hl) h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩

theorem card_ruzsaSet (hp3 : 3 ≤ p) (r : ℕ) : (ruzsaSet p r).card = p - 1 := by
  unfold ruzsaSet
  rw [card_image_of_injOn (ruzsaY_injOn hp3 r), card_range]

end

/-- **Ruzsa lower bound.** For every prime `p`, `p - 1 ≤ maxSidonSize (p (p-1))`. -/
theorem prime_sub_one_le_maxSidonSize {p : ℕ} (hp : p.Prime) :
    p - 1 ≤ maxSidonSize (p * (p - 1)) := by
  have := Fact.mk hp
  by_cases hp3 : 3 ≤ p
  · obtain ⟨g, hg⟩ := exists_primitive_root p
    have := le_maxSidonSize (ruzsaSet_isSidonIn hp3 hg)
    rwa [card_ruzsaSet hp3] at this
  · have hp2 : p = 2 := by have := hp.two_le; omega
    subst hp2
    simpa using le_maxSidonSize (N := 2) (A := {1}) ⟨by decide, isSidon_singleton 1⟩

/-- Along `N = p(p-1)`, `h(N) ≥ √N - 1/2`: the `√N` main term is attained. -/
theorem sqrt_sub_half_le_maxSidonSize {p : ℕ} (hp : p.Prime) :
    Real.sqrt ((p * (p - 1) : ℕ) : ℝ) - 1 / 2 ≤ maxSidonSize (p * (p - 1)) := by
  have h1 := prime_sub_one_le_maxSidonSize hp
  have hp1 : 1 ≤ p := hp.one_lt.le
  have hcast : ((p * (p - 1) : ℕ) : ℝ) = (p : ℝ) * ((p : ℝ) - 1) := by
    rw [Nat.cast_mul, Nat.cast_sub hp1, Nat.cast_one]
  have hsq : Real.sqrt ((p * (p - 1) : ℕ) : ℝ) ≤ (p : ℝ) - 1 / 2 := by
    rw [hcast]
    have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp1
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  have h1' : ((p - 1 : ℕ) : ℝ) ≤ maxSidonSize (p * (p - 1)) := by exact_mod_cast h1
  rw [Nat.cast_sub hp1, Nat.cast_one] at h1'
  linarith

/-- **All-`N` lower bound** (Ruzsa + Bertrand's postulate): `⌊√N⌋ / 2 ≤ h(N)` for every `N`. -/
theorem sqrt_div_two_le_maxSidonSize (N : ℕ) : Nat.sqrt N / 2 ≤ maxSidonSize N := by
  set s := Nat.sqrt N with hs
  rcases Nat.eq_zero_or_pos (s / 2) with h0 | hpos
  · rw [h0]; exact Nat.zero_le _
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (s / 2) (by omega)
  have hps : p ≤ s := by omega
  have hsN : s * s ≤ N := Nat.sqrt_le N
  have hpN : p * (p - 1) ≤ N :=
    le_trans (Nat.mul_le_mul hps (by omega)) hsN
  calc s / 2 ≤ p - 1 := by omega
    _ ≤ maxSidonSize (p * (p - 1)) := prime_sub_one_le_maxSidonSize hp
    _ ≤ maxSidonSize N := maxSidonSize_mono hpN

end Erdos30
