import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R4_H1_R3_H1_R2_H2_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H1_R3_H1_R2_H2_R1.H1 := by
  intro p a d hp hp2 ha hd hmin
  have := Fact.mk hp
  have hj : ∀ j, p ∣ 1 + 2 ^ j ↔ (2 : ZMod p) ^ j = -1 := by
    intro j
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    constructor <;> intro h <;> linear_combination h
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this)
  have hd' := (hj d).mp hd
  have hd0 : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h0 | h0
    · subst h0
      exact absurd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (by simpa using hd)) hp2
    · exact h0
  -- every exponent m with 2^m = ±1 is a multiple of d
  have key : ∀ m, ((2 : ZMod p) ^ m = -1 ∨ (2 : ZMod p) ^ m = 1) → d ∣ m := by
    intro m hm
    have hm' : (2 : ZMod p) ^ m = (-1) ^ (m / d) * 2 ^ (m % d) := by
      conv_lhs => rw [← Nat.div_add_mod m d, pow_add, pow_mul, hd']
    rcases Nat.eq_zero_or_pos (m % d) with h0 | hpos
    · exact Nat.dvd_of_mod_eq_zero h0
    exfalso
    have hlt : m % d < d := Nat.mod_lt _ hd0
    have hr : (2 : ZMod p) ^ (m % d) = -1 ∨ (2 : ZMod p) ^ (m % d) = 1 := by
      rcases neg_one_pow_eq_or (ZMod p) (m / d) with h | h <;> rw [h] at hm' <;>
        rcases hm with hm | hm <;> rw [hm] at hm' <;>
        first
        | exact Or.inl (by linear_combination hm')
        | exact Or.inl (by linear_combination -hm')
        | exact Or.inr (by linear_combination hm')
        | exact Or.inr (by linear_combination -hm')
    rcases hr with hr | hr
    · exact hmin _ hlt ((hj _).mpr hr)
    · apply hmin (d - m % d) (by omega)
      rw [hj]
      have : (2 : ZMod p) ^ d = 2 ^ (d - m % d) * 2 ^ (m % d) := by
        rw [← pow_add, Nat.sub_add_cancel hlt.le]
      rw [hr, mul_one] at this
      rw [← this, hd']
  exact Nat.dvd_gcd (key a (Or.inl ((hj a).mp ha)))
    (key (p - 1) (Or.inr (ZMod.pow_card_sub_one_eq_one h2)))
