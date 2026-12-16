import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1_H1_R1_H3_R2_H2_R1

private theorem ord_aux (r ℓ k : ℕ) [Fact r.Prime] (hℓ : ℓ.Prime) (hk : 0 < k) (z : ZMod r)
    (h1 : z ^ (ℓ ^ k) = -1) (h2 : z ^ (ℓ ^ (k - 1)) ≠ -1) : ℓ ^ k ∣ r - 1 := by
  by_contra hn
  have hz0 : z ≠ 0 := by
    intro h
    rw [h, zero_pow (pow_pos hℓ.pos k).ne'] at h1
    exact one_ne_zero (neg_eq_zero.mp h1.symm)
  have hF := ZMod.pow_card_sub_one_eq_one hz0
  have h2k : z ^ (2 * ℓ ^ k) = 1 := by rw [mul_comm, pow_mul, h1]; norm_num
  have hg := pow_gcd_eq_one.mpr ⟨hF, h2k⟩
  have hgd : Nat.gcd (r - 1) (2 * ℓ ^ k) ∣ 2 * ℓ ^ (k - 1) := by
    obtain ⟨a, b, ha, hb, hab⟩ := Nat.dvd_mul.mp (Nat.gcd_dvd_right (r - 1) (2 * ℓ ^ k))
    obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow hℓ).mp hb
    have hik : i ≠ k := by
      rintro rfl
      exact hn ((Dvd.intro_left a hab).trans (Nat.gcd_dvd_left _ _))
    rw [← hab]
    exact Nat.mul_dvd_mul ha (pow_dvd_pow ℓ (by omega))
  obtain ⟨c, hc⟩ := hgd
  have ht2 : z ^ (ℓ ^ (k - 1)) * z ^ (ℓ ^ (k - 1)) = 1 := by
    rw [← pow_add, ← two_mul, hc, pow_mul, hg, one_pow]
  have hpow : z ^ (ℓ ^ k) = (z ^ (ℓ ^ (k - 1))) ^ ℓ := by
    rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel hk]
  rcases mul_self_eq_one_iff.mp ht2 with h | h
  · rw [hpow, h, one_pow] at h1
    exact h2 (h.trans h1)
  · exact h2 h

private theorem phi3_aux (u : ℕ) (hu : 3 ≤ u) : ∃ r : ℕ, r.Prime ∧ r ∣ u ^ 3 + 1 ∧ ¬ r ∣ u + 1 := by
  have hdvd : u + 1 ∣ u ^ 3 + 1 := by
    have := (show Odd 3 by decide).nat_add_dvd_pow_add_pow u 1
    simpa using this
  obtain ⟨F, hF⟩ := hdvd
  have hFZ : (F : ℤ) = (u : ℤ) ^ 2 - u + 1 := by
    have h0 := congrArg (Nat.cast : ℕ → ℤ) hF
    push_cast at h0
    have h1 : ((u : ℤ) + 1) * F = ((u : ℤ) + 1) * ((u : ℤ) ^ 2 - u + 1) := by
      linear_combination -h0
    exact mul_left_cancel₀ (by positivity) h1
  have hu3 : (3 : ℤ) ≤ u := by exact_mod_cast hu
  have hF3 : 3 < F := by
    have : (3 : ℤ) < F := by rw [hFZ]; nlinarith
    exact_mod_cast this
  have hF9 : ¬ 9 ∣ F := by
    intro h9
    have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
    have h3F : ((F : ℕ) : ZMod 3) = 0 :=
      (ZMod.natCast_eq_zero_iff F 3).mpr (dvd_trans (by norm_num) h9)
    have hz3 : 3 ∣ u + 1 := by
      have h0 := congrArg (Nat.cast : ℕ → ZMod 3) hF
      push_cast at h0
      rw [ZMod.pow_card, h3F, mul_zero] at h0
      rw [← ZMod.natCast_eq_zero_iff]; push_cast; exact h0
    obtain ⟨t, ht⟩ := hz3
    have hzt : (u : ℤ) = 3 * t - 1 := by
      have := congrArg (Nat.cast : ℕ → ℤ) ht; push_cast at this; linarith
    have hFt : (F : ℤ) = 9 * (t ^ 2 - t) + 3 := by
      rw [hFZ, hzt]; ring
    have : (9 : ℤ) ∣ F := Int.natCast_dvd_natCast.mpr h9
    omega
  have hF0 : F ≠ 0 := by omega
  obtain ⟨p, hp, hpF, hp3⟩ : ∃ p, p.Prime ∧ p ∣ F ∧ p ≠ 3 := by
    by_contra hcon
    have hall : ∀ {d : ℕ}, d.Prime → d ∣ F → d = 3 := fun {d} hd hdF => by
      by_contra hne; exact hcon ⟨d, hd, hdF, hne⟩
    have hpow := Nat.eq_prime_pow_of_unique_prime_dvd hF0 hall
    generalize F.primeFactorsList.length = i at hpow
    rcases i with _ | _ | i
    · omega
    · omega
    · exact hF9 ⟨3 ^ i, by rw [hpow]; ring⟩
  refine ⟨p, hp, hpF.trans ⟨u + 1, by rw [hF, mul_comm]⟩, fun hpu => ?_⟩
  have := Fact.mk hp
  have hFp : ((F : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff F p).mpr hpF
  have hup : (u : ZMod p) = -1 := by
    have h0 := (ZMod.natCast_eq_zero_iff (u + 1) p).mpr hpu
    push_cast at h0; linear_combination h0
  have hΦ := congrArg (Int.cast : ℤ → ZMod p) hFZ
  push_cast at hΦ
  rw [hup, hFp] at hΦ
  norm_num at hΦ
  have h6 : ((3 : ℕ) : ZMod p) = 0 := by exact_mod_cast hΦ.symm
  rw [ZMod.natCast_eq_zero_iff] at h6
  exact hp3 ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h6)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1_H1_R1_H3_R2_H2_R1.H1 := by
  intro p a hp _
  set v := a.factorization 3 with hv
  obtain ⟨m, hm⟩ : 3 ^ v ∣ a := Nat.ordProj_dvd a 3
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · simp only [mul_zero] at hm
    simp [hv, hm]
  have hw : 2 ≤ p ^ m := le_trans hp.two_le (Nat.le_self_pow hm0.ne' p)
  have hz : ∀ i, 3 ≤ (p ^ m) ^ (3 ^ (i + 1)) := fun i => by
    calc 3 ≤ 2 ^ 3 ^ 1 := by norm_num
      _ ≤ (p ^ m) ^ 3 ^ 1 := Nat.pow_le_pow_left hw _
      _ ≤ (p ^ m) ^ (3 ^ (i + 1)) := Nat.pow_le_pow_right (by omega)
          (Nat.pow_le_pow_right (by norm_num) (by omega))
  choose r hr using fun i => phi3_aux ((p ^ m) ^ (3 ^ (i + 1))) (hz i)
  have hmod : ∀ i, r i % 9 = 1 := by
    intro i
    obtain ⟨hrp, hr1, hr2⟩ := hr i
    have := Fact.mk hrp
    have h1 : (((p ^ m : ℕ)) : ZMod (r i)) ^ (3 ^ (i + 2)) = -1 := by
      have h0 := (ZMod.natCast_eq_zero_iff _ _).mpr hr1
      push_cast at h0 ⊢
      rw [pow_succ 3 (i + 1), pow_mul]; linear_combination h0
    have h2 : (((p ^ m : ℕ)) : ZMod (r i)) ^ (3 ^ (i + 2 - 1)) ≠ -1 := by
      intro h0
      apply hr2
      rw [← ZMod.natCast_eq_zero_iff]
      push_cast at h0 ⊢
      rw [h0]; ring
    have h3 := ord_aux (r i) 3 (i + 2) (by norm_num) (by omega) _ h1 h2
    obtain ⟨t, ht⟩ := (pow_dvd_pow 3 (show 2 ≤ i + 2 by omega)).trans h3
    have := hrp.two_le
    omega
  have hdvd : ∀ i, i + 2 ≤ v → r i ∣ 1 + p ^ a := by
    intro i hi
    obtain ⟨d, hd⟩ : ∃ d, v = i + 2 + d := ⟨v - (i + 2), by omega⟩
    have h1 : ((p ^ m) ^ (3 ^ (i + 1))) ^ 3 + 1 ∣ 1 + p ^ a := by
      have hodd : Odd (3 ^ d) := Odd.pow (by decide)
      have := hodd.nat_add_dvd_pow_add_pow (((p ^ m) ^ (3 ^ (i + 1))) ^ 3) 1
      rw [one_pow] at this
      have heq : 1 + p ^ a = (((p ^ m) ^ 3 ^ (i + 1)) ^ 3) ^ 3 ^ d + 1 := by
        rw [add_comm, hm, hd, ← pow_mul, ← pow_mul, ← pow_mul]
        congr 2
        rw [pow_add, pow_succ, pow_succ]
        ring
      rw [heq]; exact this
    exact (hr i).2.1.trans h1
  have hsep : ∀ i j, i < j → r i ≠ r j := by
    intro i j hij heq
    obtain ⟨hrp, hr1, _⟩ := hr i
    obtain ⟨_, _, hr2⟩ := hr j
    have := Fact.mk hrp
    obtain ⟨d, rfl⟩ : ∃ d, j = i + 1 + d := ⟨j - (i + 1), by omega⟩
    apply hr2
    rw [← heq, ← ZMod.natCast_eq_zero_iff]
    have h0 := (ZMod.natCast_eq_zero_iff _ _).mpr hr1
    push_cast at h0 ⊢
    have h6 : (((p : ZMod (r i)) ^ m) ^ 3 ^ (i + 1)) ^ 3 = -1 := by linear_combination h0
    have h7 : ((p : ZMod (r i)) ^ m) ^ 3 ^ (i + 1 + d + 1) =
        ((((p : ZMod (r i)) ^ m) ^ 3 ^ (i + 1)) ^ 3) ^ 3 ^ d := by
      rw [← pow_mul, ← pow_mul, ← pow_mul, pow_add, pow_succ, pow_succ]
      ring
    rw [h7, h6, (Odd.pow (by decide : Odd 3)).neg_one_pow]
    ring
  have hsub : (Finset.range (v - 1)).image r ⊆
      (1 + p ^ a).primeFactors.filter (fun q => q % 9 = 1) := by
    intro q hq
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hq
    exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨(hr i).1,
      hdvd i (by have := Finset.mem_range.mp hi; omega), by positivity⟩, hmod i⟩
  have hinj : Set.InjOn r (Finset.range (v - 1)) := by
    intro i _ j _ hij
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact hsep i j h hij
    · exact hsep j i h hij.symm
  have := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj, Finset.card_range] at this
  omega
