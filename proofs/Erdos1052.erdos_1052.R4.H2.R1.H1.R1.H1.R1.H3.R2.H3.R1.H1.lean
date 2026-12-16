import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R1_H1_R1_H3_R2_H3_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R1_H1_R1_H3_R2_H3_R1.H1 := by
  intro q e k hq he hk hd
  obtain ⟨m, rfl⟩ := hd
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · simp [h] at he
    · exact h
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  set z := q ^ (m * 5 ^ j) with hz
  have hqe : q ^ (5 ^ (j + 1) * m) = z ^ 5 := by
    rw [hz, ← pow_mul]; congr 1; ring
  have hz2 : 2 ≤ z := le_trans hq.two_le (Nat.le_self_pow (by positivity) q)
  have hdvd : z + 1 ∣ z ^ 5 + 1 := by
    have := (show Odd 5 by decide).nat_add_dvd_pow_add_pow z 1
    simpa using this
  obtain ⟨F, hF⟩ := hdvd
  have hFZ : (F : ℤ) = (z : ℤ) ^ 4 - z ^ 3 + z ^ 2 - z + 1 := by
    have h0 := congrArg (Nat.cast : ℕ → ℤ) hF
    push_cast at h0
    have h1 : ((z : ℤ) + 1) * F = ((z : ℤ) + 1) * ((z : ℤ) ^ 4 - z ^ 3 + z ^ 2 - z + 1) := by
      linear_combination -h0
    exact mul_left_cancel₀ (by positivity) h1
  have hz2' : (2 : ℤ) ≤ z := by exact_mod_cast hz2
  have hF5 : 5 < F := by
    have : (5 : ℤ) < F := by
      rw [hFZ]; nlinarith [mul_le_mul hz2' hz2' (by norm_num) (by positivity),
        pow_le_pow_left₀ (by norm_num) hz2' 3]
    exact_mod_cast this
  have hF25 : ¬ 25 ∣ F := by
    intro h25
    have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    have h5F : ((F : ℕ) : ZMod 5) = 0 := (ZMod.natCast_eq_zero_iff F 5).mpr (dvd_trans (by norm_num) h25)
    have hz5 : 5 ∣ z + 1 := by
      have h0 := congrArg (Nat.cast : ℕ → ZMod 5) hF
      push_cast at h0
      rw [ZMod.pow_card, h5F, mul_zero] at h0
      rw [← ZMod.natCast_eq_zero_iff]; push_cast; exact h0
    obtain ⟨t, ht⟩ := hz5
    have hzt : (z : ℤ) = 5 * t - 1 := by
      have := congrArg (Nat.cast : ℕ → ℤ) ht; push_cast at this; linarith
    have hFt : (F : ℤ) = 25 * (25 * t ^ 4 - 25 * t ^ 3 + 10 * t ^ 2 - 2 * t) + 5 := by
      rw [hFZ, hzt]; ring
    have : (25 : ℤ) ∣ F := Int.natCast_dvd_natCast.mpr h25
    omega
  have hF0 : F ≠ 0 := by omega
  obtain ⟨p, hp, hpF, hp5⟩ : ∃ p, p.Prime ∧ p ∣ F ∧ p ≠ 5 := by
    by_contra hcon
    have hall : ∀ {d : ℕ}, d.Prime → d ∣ F → d = 5 := fun {d} hd hdF => by
      by_contra hne; exact hcon ⟨d, hd, hdF, hne⟩
    have hpow := Nat.eq_prime_pow_of_unique_prime_dvd hF0 hall
    generalize F.primeFactorsList.length = i at hpow
    rcases i with _ | _ | i
    · omega
    · omega
    · exact hF25 ⟨5 ^ i, by rw [hpow]; ring⟩
  refine ⟨p, hp, ?_, ?_⟩
  · rw [hqe]; exact hpF.trans ⟨z + 1, by rw [add_comm, hF, mul_comm]⟩
  · by_contra hn
    have := Fact.mk hp
    have hpz5 : p ∣ z ^ 5 + 1 := hpF.trans ⟨z + 1, by rw [hF, mul_comm]⟩
    have hqp : (q : ZMod p) ≠ 0 := by
      intro h0
      rw [ZMod.natCast_eq_zero_iff] at h0
      have hpz : p ∣ z := by rw [hz]; exact dvd_pow h0 (by positivity)
      have hz' : p ∣ z ^ 5 := dvd_pow hpz (by norm_num)
      have : p ∣ 1 := (Nat.dvd_add_right hz').mp hpz5
      exact hp.one_lt.ne' (Nat.dvd_one.mp this)
    have hFp : ((F : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff F p).mpr hpF
    have hΦ : ((F : ℕ) : ZMod p) = (z : ZMod p) ^ 4 - z ^ 3 + z ^ 2 - z + 1 := by
      have := congrArg (Int.cast : ℤ → ZMod p) hFZ; push_cast at this; exact this
    have hz5 : (z : ZMod p) ^ 5 = -1 := by
      have h0 := congrArg (Nat.cast : ℕ → ZMod p) hF
      push_cast at h0
      rw [hFp, mul_zero] at h0
      linear_combination h0
    have hzy : (z : ZMod p) = ((q : ZMod p) ^ m) ^ (5 ^ j) := by rw [hz]; push_cast; rw [pow_mul]
    have hy0 : (q : ZMod p) ^ m ≠ 0 := pow_ne_zero _ hqp
    have h1 : ((q : ZMod p) ^ m) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hy0
    have h2 : ((q : ZMod p) ^ m) ^ (2 * 5 ^ (j + 1)) = 1 := by
      rw [show 2 * 5 ^ (j + 1) = 5 ^ j * 10 by ring, pow_mul, ← hzy,
        show (10 : ℕ) = 5 * 2 by norm_num, pow_mul, hz5]
      norm_num
    have hg := pow_gcd_eq_one.mpr ⟨h1, h2⟩
    have hgd : Nat.gcd (p - 1) (2 * 5 ^ (j + 1)) ∣ 2 * 5 ^ j := by
      obtain ⟨a, b, ha, hb, hab⟩ := Nat.dvd_mul.mp (Nat.gcd_dvd_right (p - 1) (2 * 5 ^ (j + 1)))
      obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 5)).mp hb
      have hik : i ≠ j + 1 := by
        rintro rfl
        exact hn ((Dvd.intro_left a hab).trans (Nat.gcd_dvd_left _ _))
      rw [← hab]
      exact Nat.mul_dvd_mul ha (pow_dvd_pow 5 (by omega))
    obtain ⟨c, hc⟩ := hgd
    have h3 : ((q : ZMod p) ^ m) ^ (2 * 5 ^ j) = 1 := by rw [hc, pow_mul, hg, one_pow]
    have h4 : (z : ZMod p) * z = 1 := by
      rw [hzy, ← pow_add, ← two_mul]; exact h3
    rcases mul_self_eq_one_iff.mp h4 with h5 | h5
    · rw [hΦ, h5] at hFp; norm_num at hFp
    · rw [hΦ, h5] at hFp
      norm_num at hFp
      have h6 : ((5 : ℕ) : ZMod p) = 0 := by exact_mod_cast hFp
      rw [ZMod.natCast_eq_zero_iff] at h6
      exact hp5 ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h6)
