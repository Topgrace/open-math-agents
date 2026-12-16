import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R4_H2_R3_H2_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H2_R3_H2_R1.H2 := by
  intro W h1 hmul h2 hp t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    rcases Nat.lt_or_ge t 2 with ht | ht
    · interval_cases t <;> simp [h1]
    · by_cases htp : t.Prime
      · rcases htp.eq_two_or_odd' with rfl | ⟨k, hk⟩
        · rw [h2]; simp
        · rw [hp 2 t htp (by omega), if_neg (by omega), zero_add,
            show 1 + t = 2 * (k + 1) by omega, hmul 2 2 (k + 1) (by norm_num) (by omega), h2,
            if_pos rfl, pow_add, pow_one]
          have := ih (k + 1) (by omega)
          omega
      · have hmf := (Nat.not_prime_iff_minFac_lt ht).mp htp
        have ha2 := (Nat.minFac_prime (show t ≠ 1 by omega)).two_le
        obtain ⟨b, hb⟩ := Nat.minFac_dvd t
        have hb1 : 1 < b := by
          by_contra h
          interval_cases b <;> omega
        have hbt : b < t := by nlinarith
        rw [hb, hmul 2 _ b (by omega) (by omega), pow_add]
        exact Nat.mul_le_mul (ih _ hmf) (ih b hbt)
