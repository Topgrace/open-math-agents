import OMAReductions.R_Erdos142_erdos_142_variants_lower_R60_H3_R1_H1_R2

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R60_H3_R1_H1_R2.H2 := by
  intro C
  obtain ⟨N, h⟩ := Filter.eventually_atTop.1 ((tendsto_pow_const_div_const_pow_of_one_lt C (one_lt_two (α := ℝ))).eventually_lt_const (show (0:ℝ) < 1 / 4 ^ C by positivity))
  refine ⟨N + C, fun m hm => (Nat.pow_le_pow_left (by omega : _ ≤ 4 * m) C).trans ?_⟩
  have := h m (by omega)
  rw [div_lt_div_iff₀ (by simp) (by simp), one_mul] at this
  rw [mul_pow, mul_comm]
  exact_mod_cast this.le
