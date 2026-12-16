import OMAReductions.R_Erdos396_erdos_396_R10_H2_R2_H3_R1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R10_H2_R2_H3_R1.H3 := by
  intro k n p hkn hp hkp h
  have hne : ∀ i ∈ Finset.range (k + 1), n - i ≠ 0 := fun i hi => by
    have := Finset.mem_range.mp hi; omega
  have hsum : (n.descFactorial (k + 1)).factorization p =
      ∑ i ∈ Finset.range (k + 1), (n - i).factorization p := by
    rw [Nat.descFactorial_eq_prod_range, Nat.factorization_prod hne, Finsupp.finsetSum_apply]
  rw [hsum] at h ⊢
  obtain ⟨i, hi, hi0⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hik := Finset.mem_range.mp hi
  have hpi : p ∣ n - i := Nat.dvd_of_factorization_pos hi0
  refine ⟨i, by omega, hpi, Finset.sum_eq_single i (fun j hj hji => ?_) (fun h => absurd hi h)⟩
  have hjk := Finset.mem_range.mp hj
  by_contra hj0
  have hpj : p ∣ n - j := Nat.dvd_of_factorization_pos hj0
  rcases Nat.lt_or_gt_of_ne hji with hlt | hgt
  · have := Nat.dvd_sub hpj hpi
    rw [show n - j - (n - i) = i - j by omega] at this
    have := Nat.le_of_dvd (by omega) this
    omega
  · have := Nat.dvd_sub hpi hpj
    rw [show n - i - (n - j) = j - i by omega] at this
    have := Nat.le_of_dvd (by omega) this
    omega
