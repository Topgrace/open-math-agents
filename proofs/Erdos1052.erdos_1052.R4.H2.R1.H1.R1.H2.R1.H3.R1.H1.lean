import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R1_H2_R1_H3_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro S f p
  rw [← Finset.prod_filter_mul_prod_filter_not S (fun q => p ∣ f q), ← Finset.prod_const]
  exact Dvd.dvd.mul_right (Finset.prod_dvd_prod_of_dvd _ _ fun q hq => (Finset.mem_filter.mp hq).2) _
