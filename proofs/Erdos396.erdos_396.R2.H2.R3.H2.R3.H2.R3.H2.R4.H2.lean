import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R3_H2_R4

open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R3_H2_R4.H2 := by
  intro p q i hp hi hq
  have := Fact.mk hp
  have hp1 := hp.one_lt
  -- Kummer: a carry of q + q at digit j becomes a carry of m + m at digit j + 1
  have key : ∀ m, p ∣ m.centralBinom ↔
      ∃ j ∈ Ico 1 (m + m + 1), p ^ j ≤ m % p ^ j + m % p ^ j := by
    intro m
    have hne : (m + m).choose m ≠ 0 := (Nat.choose_pos (by omega)).ne'
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul, dvd_iff_padicValNat_ne_zero hne,
      padicValNat_choose' (b := m + m + 1) (Nat.lt_succ_of_le (Nat.log_le_self _ _)),
      ← Nat.pos_iff_ne_zero, Finset.card_pos]
    simp [Finset.Nonempty]
  obtain ⟨j, hj, hc⟩ := (key q).1 hq
  rw [Finset.mem_Ico] at hj
  have e1 : (p * q + i) % p = i := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]
  have e2 : (p * q + i) / p = q := by
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ hp.pos, Nat.div_eq_of_lt hi, zero_add]
  have hmod : (p * q + i) % p ^ (j + 1) = i + p * (q % p ^ j) := by
    rw [pow_succ', Nat.mod_mul, e1, e2]
  refine (key _).2 ⟨j + 1, ?_, ?_⟩
  · have : p ^ (j + 1) ≤ (p * q + i) % p ^ (j + 1) + (p * q + i) % p ^ (j + 1) := by
      rw [hmod, pow_succ']; nlinarith
    have hlt := Nat.lt_pow_self (n := j + 1) hp1
    have hle := Nat.mod_le (p * q + i) (p ^ (j + 1))
    rw [Finset.mem_Ico]; omega
  · rw [hmod, pow_succ']; nlinarith
