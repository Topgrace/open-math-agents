import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R2_H1_R2_H2_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R2_H1_R2_H2_R1.H3 := by
  intro p q a hp hp2 hq hdiv
  have := Fact.mk hp
  have hodd : Odd p := hp.odd_of_ne_two hp2
  have ha : a ≠ 0 := by
    rintro rfl
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (by simpa using hdiv))
  have hpq : ¬ p ∣ q := fun h => by
    have h1 : p ∣ 1 := (Nat.dvd_add_left (dvd_pow h ha)).mp hdiv
    exact hp.one_lt.ne' (Nat.dvd_one.mp h1)
  have hp1 : p - 1 ≠ 0 := by have := hp.two_le; omega
  have hx1 : 1 < q ^ (p - 1) := Nat.one_lt_pow hp1 hq.one_lt
  have hxy : p ∣ q ^ (p - 1) - 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hx1.le]
    have hq0 : (q : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
    push_cast
    rw [ZMod.pow_card_sub_one_eq_one hq0, sub_self]
  have hx : ¬ p ∣ q ^ (p - 1) := fun h => hpq (hp.dvd_of_dvd_pow h)
  have hLTE := padicValNat.pow_sub_pow (x := q ^ (p - 1)) (y := 1) hodd hx1 hxy hx
    (n := 2 * a) (by omega)
  have h2a : padicValNat p (2 * a) = padicValNat p a := by
    rw [padicValNat.mul (by norm_num) ha,
      padicValNat.eq_zero_of_not_dvd (fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)),
      zero_add]
  have hd : 1 + q ^ a ∣ (q ^ (p - 1)) ^ (2 * a) - 1 ^ (2 * a) := by
    have e : (q ^ (p - 1)) ^ (2 * a) = (q ^ a * q ^ a) ^ (p - 1) := by
      rw [← pow_mul, ← pow_add, ← pow_mul]; ring_nf
    have hg := Nat.sub_dvd_pow_sub_pow (q ^ a * q ^ a) 1 (p - 1)
    rw [one_pow] at hg
    rw [e, one_pow]
    refine Dvd.dvd.trans ?_ hg
    exact Dvd.intro (q ^ a - 1) (by
      have : 1 ≤ q ^ a := Nat.one_le_pow _ _ hq.pos
      have h11 : 1 ≤ q ^ a * q ^ a := by nlinarith
      zify [this, h11]
      ring)
  have hne : (q ^ (p - 1)) ^ (2 * a) - 1 ^ (2 * a) ≠ 0 := by
    have := Nat.one_lt_pow (by omega : 2 * a ≠ 0) hx1
    simp; omega
  have hle := (Nat.factorization_le_iff_dvd (by positivity) hne).mpr hd p
  rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp, Nat.factorization_def _ hp] at *
  omega
