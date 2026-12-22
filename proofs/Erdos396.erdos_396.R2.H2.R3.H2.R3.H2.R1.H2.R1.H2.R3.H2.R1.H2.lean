import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R1_H2_R1_H2_R3_H2_R1

open Filter Real in
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R1_H2_R1_H2_R3_H2_R1.H2 := by
  intro A _
  obtain ⟨N, h⟩ := eventually_atTop.1 (tendsto_natCast_atTop_atTop.eventually ((Chebyshev.eventually_primeCounting_le one_pos).and ((tendsto_log_atTop.eventually_ge_atTop (A * (log 4 + 1))).and (eventually_gt_atTop 1))))
  refine ⟨N, fun X hX => ?_⟩
  obtain ⟨a, b, c⟩ := h X hX
  rw [Nat.floor_natCast, le_div_iff₀ (log_pos c)] at a
  rw [← Nat.count_eq_card_filter_range]
  refine (Nat.mul_le_mul_left A (Nat.count_monotone _ X.le_succ)).trans ?_
  have : (A * Nat.primeCounting X : ℝ) ≤ X := le_of_mul_le_mul_right (by nlinarith) (log_pos c)
  exact_mod_cast this
