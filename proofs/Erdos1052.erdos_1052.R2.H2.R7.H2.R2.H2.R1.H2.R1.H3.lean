import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R7_H2_R2_H2_R1_H2_R1

open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H2_R2_H2_R1_H2_R1.H3 := by
  intro A d T hT h
  refine ⟨∑ p ∈ T, (p + 1).factorization 2, ?_⟩
  have hP : (∏ p ∈ T, (p : ℚ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => by exact_mod_cast (hT p hp).ne'
  have h1 : ∏ p ∈ T, (1 + 1 / (p : ℚ)) = (∏ p ∈ T, (2 : ℚ) ^ ((p + 1).factorization 2)) *
      (∏ p ∈ T, ((ordCompl[2] (p + 1) : ℕ) : ℚ)) / ∏ p ∈ T, (p : ℚ) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (hT p hp).ne'
    have hq : (2 : ℚ) ^ ((p + 1).factorization 2) * ((ordCompl[2] (p + 1) : ℕ) : ℚ) = p + 1 := by
      exact_mod_cast Nat.ordProj_mul_ordCompl_eq_self (p + 1) 2
    rw [hq]; field_simp
  have h2 : ((A * ∏ p ∈ T, ordCompl[2] (p + 1) : ℕ) : ℚ) = ((d * ∏ p ∈ T, p : ℕ) : ℚ) := by rw [h]
  rw [Nat.cast_mul, Nat.cast_prod, Nat.cast_mul, Nat.cast_prod] at h2
  rw [h1, Finset.prod_pow_eq_pow_sum, ← mul_div_assoc, mul_left_comm, h2, mul_div_assoc,
    mul_div_cancel_right₀ _ hP, mul_comm]
