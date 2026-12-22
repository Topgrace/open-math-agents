import OMAReductions.R_Erdos137_erdos_137_R1_H2_R2

-- Credit: @poyih
theorem OMA.solution : OMA.R_Erdos137_erdos_137_R1_H2_R2.H2 := by
  intro e a b p hp
  have h := Nat.prime_of_mem_primeFactors hp
  have k {x n} (d : p ∣ x ^ (n + 2)) := (pow_dvd_pow_of_dvd (h.dvd_of_dvd_pow d) 2).trans (pow_dvd_pow x (Nat.le_add_left 2 n))
  rcases h.dvd_mul.1 (Nat.dvd_of_mem_primeFactors hp) with d | d
  · exact (h.dvd_mul.1 d).elim (fun d => ((k d).mul_right _).mul_right _) fun d => ((k (n := 0) d).mul_left _).mul_right _
  · exact (k (n := 1) d).mul_left _
