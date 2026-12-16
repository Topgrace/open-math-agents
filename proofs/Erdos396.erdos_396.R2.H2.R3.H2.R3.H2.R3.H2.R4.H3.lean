import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R3_H2_R4

open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R3_H2_R4.H3 := by
  rintro p m hp ⟨a, rfl⟩ hm hle
  rw [Nat.mul_div_cancel_left a hp.pos, Nat.centralBinom_eq_two_mul_choose, two_mul]
  have ha : a < p := by rw [sq] at hm; exact Nat.lt_of_mul_lt_mul_left hm
  have : p + 1 ≤ 2 * a := by nlinarith [hp.pos]
  exact hp.dvd_choose_add ha ha (by omega)
