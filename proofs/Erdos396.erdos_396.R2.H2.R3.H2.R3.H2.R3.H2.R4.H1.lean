import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R3_H2_R4

open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R3_H2_R4.H1 := by
  intro p n hp hd
  have := Fact.mk hp
  have hv := sub_one_mul_padicValNat_choose_eq_sub_sum_digits' (p := p) (k := n) (n := n)
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul] at hd
  have h1 := one_le_padicValNat_of_dvd (Nat.choose_pos (by omega)).ne' hd
  have h2 := hp.two_le
  have : 1 ≤ (p - 1) * padicValNat p ((n + n).choose n) := Nat.one_le_iff_ne_zero.mpr
    (Nat.mul_ne_zero (by omega) (by omega))
  rw [two_mul, two_mul]
  omega
