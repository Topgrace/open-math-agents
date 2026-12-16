import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro q p a hq hq2 ha
  have := Fact.mk hq
  have hab : a = q ^ a.factorization q * (a / q ^ a.factorization q) :=
    (Nat.mul_div_cancel' (Nat.ordProj_dvd a q)).symm
  generalize hk : a.factorization q = k at hab ⊢
  generalize hb : a / q ^ k = b at hab ⊢
  by_cases h1 : q ∣ 1 + p ^ a
  swap
  · rw [Nat.factorization_eq_zero_of_not_dvd h1]; exact Nat.zero_le _
  have hqp : ¬ q ∣ p := fun h => by
    have h2 : q ∣ 1 := (Nat.dvd_add_left (dvd_pow h ha.ne')).mp h1
    exact hq.one_lt.ne' (Nat.dvd_one.mp h2)
  have hmod : q ∣ p ^ b + 1 := by
    have h1' := h1
    rw [← ZMod.natCast_eq_zero_iff] at h1' ⊢
    push_cast at h1' ⊢
    rw [hab, pow_mul', ZMod.pow_card_pow] at h1'
    rwa [add_comm]
  have hL := padicValNat.pow_add_pow (p := q) (hq.odd_of_ne_two hq2) (x := p ^ b) (y := 1) hmod
    (fun h => hqp (hq.dvd_of_dvd_pow h)) (n := q ^ k) ((hq.odd_of_ne_two hq2).pow)
  rw [one_pow, ← pow_mul, padicValNat.prime_pow] at hL
  rw [Nat.factorization_def _ hq, Nat.factorization_def _ hq, add_comm 1 (p ^ a), add_comm 1 (p ^ b),
    hab, mul_comm, hL]
