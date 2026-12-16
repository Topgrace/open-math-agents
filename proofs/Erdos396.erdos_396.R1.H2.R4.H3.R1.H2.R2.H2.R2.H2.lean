import OMAReductions.R_Erdos396_erdos_396_R1_H2_R4_H3_R1_H2_R2_H2_R2

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R4_H3_R1_H2_R2_H2_R2.H2 := by
  intro s q i e hi he n r hr
  rw [Finset.mem_Ico] at hr
  obtain ⟨a, rfl⟩ : ∃ a, s = a + e := ⟨s - e, by omega⟩
  obtain ⟨c, rfl⟩ : ∃ c, r = a + c := ⟨r - a, by omega⟩
  have hc1 : 1 ≤ c := by omega
  have hN : 2 ^ (a + e) = 2 ^ c * 2 ^ (a + e - c) := by rw [← pow_add]; congr 1; omega
  have h1 : 1 ≤ 2 ^ (a + e - c) := Nat.one_le_two_pow
  have h2 : 2 ≤ 2 ^ c := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ c := Nat.pow_le_pow_right (by norm_num) hc1
  -- X = 2^(a+e) q + (2^(a+e) - 1) leaves 2^c - 1 modulo 2^c
  have hX : 2 ^ (a + e) * q + (2 ^ (a + e) - 1) =
      2 ^ c * (2 ^ (a + e - c) * q + (2 ^ (a + e - c) - 1)) + (2 ^ c - 1) := by
    rw [hN]
    zify [Nat.one_le_two_pow, Nat.mul_le_mul (by omega : 1 ≤ 2 ^ c) h1, h1, (by omega : 1 ≤ 2 ^ c)]
    ring
  have hXmod : (2 ^ (a + e) * q + (2 ^ (a + e) - 1)) % 2 ^ c = 2 ^ c - 1 := by
    rw [hX, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hn : n = (2 ^ (a + e) * q + (2 ^ (a + e) - 1)) * 2 ^ (a + e) + i := rfl
  generalize 2 ^ (a + e) * q + (2 ^ (a + e) - 1) = X at hXmod hX hn
  have hY : n / 2 ^ e = X * 2 ^ a + i / 2 ^ e := by
    rw [hn, pow_add, ← mul_assoc, Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity),
      Nat.add_comm]
  have hj : i / 2 ^ e < 2 ^ a := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]; exact hi
  have e1 : (X * 2 ^ a + i / 2 ^ e) % 2 ^ a = i / 2 ^ e := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
  have e2 : (X * 2 ^ a + i / 2 ^ e) / 2 ^ a = X := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hj, zero_add]
  rw [hY, pow_add, Nat.mod_mul, e1, e2, hXmod]
  generalize 2 ^ c = C at h2 ⊢
  obtain ⟨u, rfl⟩ : ∃ u, C = u + 2 := ⟨C - 2, by omega⟩
  rw [show u + 2 - 1 = u + 1 by omega]
  calc 2 ^ a * (u + 2) ≤ 2 ^ a * (2 * (u + 1)) := Nat.mul_le_mul_left _ (by omega)
    _ = 2 * (2 ^ a * (u + 1)) := by ring
    _ ≤ 2 * (i / 2 ^ e + 2 ^ a * (u + 1)) := Nat.mul_le_mul_left 2 (Nat.le_add_left _ _)
