import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R5_H3_R2_H2_R1_H2_R2_H1_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H3_R2_H2_R1_H2_R2_H1_R1.H3 := by
  intro S hS hsum
  have key : 1 ≤ ∏ p ∈ S, (1 + 1 / (p : ℚ)) ∧
      (∏ p ∈ S, (1 + 1 / (p : ℚ))) * (1 - ∑ p ∈ S, 1 / ((p : ℚ) - 1)) ≤ 1 := by
    clear hsum
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      obtain ⟨h1, h2⟩ := ih fun p hp => hS p (Finset.mem_insert_of_mem hp)
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      have ha2 : (2 : ℚ) ≤ a := by exact_mod_cast hS a (Finset.mem_insert_self a s)
      set P := ∏ p ∈ s, (1 + 1 / (p : ℚ))
      set T := ∑ p ∈ s, 1 / ((p : ℚ) - 1)
      have hu : 0 < 1 / (a : ℚ) := by positivity
      have huv : 1 / (a : ℚ) ≤ 1 / ((a : ℚ) - 1) :=
        one_div_le_one_div_of_le (by linarith) (by linarith)
      set u := 1 / (a : ℚ)
      set v := 1 / ((a : ℚ) - 1)
      refine ⟨by nlinarith, ?_⟩
      have e : (1 + u) * P * (1 - (v + T)) = (1 + u) * (P * (1 - T)) - (1 + u) * P * v := by ring
      rw [e]
      nlinarith [mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℚ) ≤ 1 + u),
        mul_nonneg (mul_nonneg hu.le (by linarith : (0 : ℚ) ≤ P)) (by linarith : (0 : ℚ) ≤ v)]
  obtain ⟨h1, h2⟩ := key
  nlinarith
