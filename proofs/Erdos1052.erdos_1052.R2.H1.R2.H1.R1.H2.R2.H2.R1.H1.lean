import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R2_H2_R1

-- Credit: @dogaozden
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R2_H2_R1.H1 := by
  rintro d r h0 ⟨k, h⟩ hn
  have hk : ¬ 2 ∣ k := fun ⟨m, e⟩ => hn ⟨m, by rw [e, mul_left_comm] at h; omega⟩
  refine ⟨(Nat.prime_two.dvd_mul.1 ⟨r, h.symm⟩).resolve_right hk, ?_⟩
  have := congrArg (padicValNat 2) h
  rw [padicValNat.mul two_ne_zero (by rintro rfl; simp at hn), padicValNat.mul h0 (by omega), padicValNat.eq_zero_of_not_dvd hk] at this
  simp at this; omega
