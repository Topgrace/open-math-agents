import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R2_H1_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R2_H1_R1_H2_R1.H1 := by
  intro q e p he hp h1 h2
  obtain ⟨k, h⟩ := one_pow (M := ℕ) e ▸ he.nat_add_dvd_pow_add_pow 1 q
  have g := mul_neg_geom_sum (-(q:ℤ)) e
  rw [he.neg_pow, sub_neg_eq_add, sub_neg_eq_add] at g
  rw [h, Nat.mul_div_cancel_left _ (by omega), ← ZMod.natCast_eq_zero_iff] at h2
  have := congrArg ((↑) : ℤ → ZMod p) (mul_left_cancel₀ (by positivity) (g.trans (mod_cast h : _ = (1 + q : ℤ) * k)))
  rw [← ZMod.natCast_eq_zero_iff] at h1 ⊢
  simp_all [show (-q : ZMod p) = 1 by push_cast at h1; linear_combination -h1]
