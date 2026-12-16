import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1

open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro A u e Q hA hQ hsq hu h
  have hodd : ∀ p ∈ u.primeFactors, Odd p := fun p hp =>
    Odd.of_dvd_nat hu (Nat.dvd_of_mem_primeFactors hp)
  obtain ⟨N', hN'⟩ : 2 ^ u.primeFactors.card ∣ ∏ p ∈ u.primeFactors, (1 + p) := by
    rw [← Finset.prod_const]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun p hp => by
      obtain ⟨m, hm⟩ := hodd p hp; exact ⟨m + 1, by omega⟩
  have hAeq := Nat.ordProj_mul_ordCompl_eq_self A 2
  have hdiv : u ∣ ordCompl[2] A * N' := by
    have h1 : u ∣ 2 ^ (A.factorization 2 + u.primeFactors.card) * (ordCompl[2] A * N') := by
      refine ⟨2 ^ e * Q, ?_⟩
      calc 2 ^ (A.factorization 2 + u.primeFactors.card) * (ordCompl[2] A * N')
          = A * ∏ p ∈ u.primeFactors, (1 + p) := by
            rw [hN', pow_add]; conv_rhs => rw [← hAeq]
            ring
        _ = _ := by rw [h]; ring
    exact (Nat.Coprime.pow_left _ (Nat.coprime_two_left.mpr hu)).symm.dvd_of_dvd_mul_left h1
  have hO : 0 < ordCompl[2] A := Nat.ordCompl_pos 2 hA.ne'
  have hN'0 : 0 < N' := by
    rcases Nat.eq_zero_or_pos N' with h0 | h0
    · rw [h0, mul_zero] at hN'
      exact absurd hN' (Finset.prod_ne_zero_iff.mpr fun p _ => by omega)
    · exact h0
  have hge : u ≤ ordCompl[2] A * N' := Nat.le_of_dvd (by positivity) hdiv
  have hup : 3 ^ u.primeFactors.card * ∏ p ∈ u.primeFactors, (1 + p) ≤ 4 ^ u.primeFactors.card * u := by
    calc 3 ^ u.primeFactors.card * ∏ p ∈ u.primeFactors, (1 + p)
        = ∏ p ∈ u.primeFactors, (3 * (1 + p)) := by rw [Finset.prod_mul_distrib, Finset.prod_const]
      _ ≤ ∏ p ∈ u.primeFactors, (4 * p) := Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
          fun p hp => by
            have := (Nat.prime_of_mem_primeFactors hp).two_le
            obtain ⟨m, hm⟩ := hodd p hp; omega
      _ = 4 ^ u.primeFactors.card * u := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Nat.prod_primeFactors_of_squarefree hsq]
  set k := u.primeFactors.card
  set O := ordCompl[2] A
  have key : 3 ^ k * (2 ^ k * u) ≤ (O * 2 ^ k) * (2 ^ k * u) := by
    calc 3 ^ k * (2 ^ k * u) ≤ 3 ^ k * (2 ^ k * (O * N')) := by gcongr
      _ = O * (3 ^ k * (2 ^ k * N')) := by ring
      _ ≤ O * (4 ^ k * u) := by rw [← hN']; gcongr
      _ = (O * 2 ^ k) * (2 ^ k * u) := by
          rw [show (4 : ℕ) ^ k = 2 ^ k * 2 ^ k by rw [← mul_pow]; norm_num]; ring
  have h3 := Nat.le_of_mul_le_mul_right key (by have := hu.pos; positivity)
  have hk : ∀ n : ℕ, n * 2 ^ n ≤ 3 ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rcases n with _ | _ | n
      · norm_num
      · norm_num
      · rw [pow_succ, pow_succ 3]
        nlinarith [ih, pow_pos (show (0 : ℕ) < 2 by norm_num) (n + 2)]
  exact Nat.le_of_mul_le_mul_right ((hk k).trans h3) (by positivity)
