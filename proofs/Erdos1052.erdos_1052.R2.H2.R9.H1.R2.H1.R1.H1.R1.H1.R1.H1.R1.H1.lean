import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1

private theorem three_count_core (M : ℕ) (S : Finset ℕ) (hM : 0 < M) (hS : ∀ p ∈ S, p.Prime)
    (h : ∏ p ∈ S, (1 + p) ∣ M * ∏ p ∈ S, p) :
    (S.filter fun p => 3 ∣ 1 + p).card ≤ M.factorization 3 + 1 := by
  have h1 : 3 ^ (S.filter fun p => 3 ∣ 1 + p).card ∣ ∏ p ∈ S, (1 + p) := by
    rw [← Finset.prod_filter_mul_prod_filter_not S (fun p => 3 ∣ 1 + p), ← Finset.prod_const]
    exact Dvd.dvd.mul_right (Finset.prod_dvd_prod_of_dvd _ _ fun q hq => (Finset.mem_filter.mp hq).2) _
  have hR : Nat.Coprime (3 ^ (S.filter fun p => 3 ∣ 1 + p).card) (∏ p ∈ S.erase 3, p) :=
    Nat.Coprime.pow_left _ (Nat.Coprime.prod_right fun p hp =>
      (Nat.coprime_primes Nat.prime_three (hS p (Finset.mem_of_mem_erase hp))).mpr
        (Finset.ne_of_mem_erase hp).symm)
  have h2 : ∏ p ∈ S, p ∣ 3 * ∏ p ∈ S.erase 3, p := by
    by_cases h3 : 3 ∈ S
    · rw [Finset.mul_prod_erase S (fun p => p) h3]
    · rw [Finset.erase_eq_of_notMem h3]; exact Dvd.intro_left 3 rfl
  have h4 : 3 ^ (S.filter fun p => 3 ∣ 1 + p).card ∣ (M * 3) * ∏ p ∈ S.erase 3, p :=
    h1.trans (h.trans (by rw [mul_assoc]; exact Nat.mul_dvd_mul_left M h2))
  have h5 := hR.dvd_of_dvd_mul_right h4
  rw [Nat.prime_three.pow_dvd_iff_le_factorization (by positivity), Nat.factorization_mul hM.ne' (by norm_num),
    Finsupp.add_apply, Nat.prime_three.factorization_self] at h5
  exact h5

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro c a U S hc hS h
  have := three_count_core _ S (by have := hc.pos; positivity) hS (Dvd.intro_left U h)
  have e : (2 * (2 ^ a * c)).factorization 3 = c.factorization 3 := by
    rw [Nat.factorization_mul (by norm_num) (by have := hc.pos; positivity),
      Nat.factorization_mul (by positivity) (by have := hc.pos; omega),
      Finsupp.add_apply, Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply,
      Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ 3 ∣ 2)]
    simp
  omega
