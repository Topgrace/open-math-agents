import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R2_H1_R1_H2_R2_H2_R1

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

private theorem phi5_aux (u : ℕ) (hu : 2 ≤ u) : ∃ r : ℕ, r.Prime ∧ r ∣ u ^ 5 + 1 ∧ ¬ r ∣ u + 1 := by
  have hdvd : u + 1 ∣ u ^ 5 + 1 := by
    have := (show Odd 5 by decide).nat_add_dvd_pow_add_pow u 1
    simpa using this
  obtain ⟨F, hF⟩ := hdvd
  have hFZ : (F : ℤ) = (u : ℤ) ^ 4 - u ^ 3 + u ^ 2 - u + 1 := by
    have h0 := congrArg (Nat.cast : ℕ → ℤ) hF
    push_cast at h0
    have h1 : ((u : ℤ) + 1) * F = ((u : ℤ) + 1) * ((u : ℤ) ^ 4 - u ^ 3 + u ^ 2 - u + 1) := by
      linear_combination -h0
    exact mul_left_cancel₀ (by positivity) h1
  have hu2 : (2 : ℤ) ≤ u := by exact_mod_cast hu
  have hF5 : 5 < F := by
    have : (5 : ℤ) < F := by
      rw [hFZ]; nlinarith [mul_le_mul hu2 hu2 (by norm_num) (by positivity),
        pow_le_pow_left₀ (by norm_num) hu2 3]
    exact_mod_cast this
  have hF25 : ¬ 25 ∣ F := by
    intro h25
    have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    have h5F : ((F : ℕ) : ZMod 5) = 0 :=
      (ZMod.natCast_eq_zero_iff F 5).mpr (dvd_trans (by norm_num) h25)
    have hz5 : 5 ∣ u + 1 := by
      have h0 := congrArg (Nat.cast : ℕ → ZMod 5) hF
      push_cast at h0
      rw [ZMod.pow_card, h5F, mul_zero] at h0
      rw [← ZMod.natCast_eq_zero_iff]; push_cast; exact h0
    obtain ⟨t, ht⟩ := hz5
    have hzt : (u : ℤ) = 5 * t - 1 := by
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
  have h6 : ((5 : ℕ) : ZMod p) = 0 := by exact_mod_cast hΦ.symm
  rw [ZMod.natCast_eq_zero_iff] at h6
  exact hp5 ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h6)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R2_H1_R1_H2_R2_H2_R1.H1 := by
  intro p e hp he
  rw [← Nat.factorization_def e (by norm_num : (5 : ℕ).Prime)]
  set v := e.factorization 5 with hv
  obtain ⟨m, hm⟩ : 5 ^ v ∣ e := Nat.ordProj_dvd e 5
  have hm0 : m ≠ 0 := by rintro rfl; omega
  have hw : 2 ≤ p ^ m := le_trans hp.two_le (Nat.le_self_pow hm0 p)
  have hz : ∀ i, 2 ≤ (p ^ m) ^ (5 ^ i) := fun i => le_trans hw (Nat.le_self_pow (by positivity) _)
  choose r hr using fun i => phi5_aux ((p ^ m) ^ (5 ^ i)) (hz i)
  have hmod : ∀ i, r i % 5 = 1 := by
    intro i
    obtain ⟨hrp, hr1, hr2⟩ := hr i
    have := Fact.mk hrp
    have h1 : ((((p ^ m) ^ (5 ^ i) : ℕ)) : ZMod (r i)) ^ (5 ^ 1) = -1 := by
      have h0 := (ZMod.natCast_eq_zero_iff _ _).mpr hr1
      push_cast at h0 ⊢; linear_combination h0
    have h2 : ((((p ^ m) ^ (5 ^ i) : ℕ)) : ZMod (r i)) ^ (5 ^ (1 - 1)) ≠ -1 := by
      intro h0
      apply hr2
      rw [← ZMod.natCast_eq_zero_iff]
      push_cast at h0 ⊢
      have h0' : ((p : ZMod (r i)) ^ m) ^ 5 ^ i = -1 := by simpa using h0
      rw [h0']; ring
    have := ord_aux (r i) 5 1 (by norm_num) (by norm_num) _ h1 h2
    have := hrp.two_le
    omega
  have hdvd : ∀ i < v, r i ∣ 1 + p ^ e := by
    intro i hi
    obtain ⟨d, hd⟩ : ∃ d, v = i + 1 + d := ⟨v - (i + 1), by omega⟩
    have h1 : ((p ^ m) ^ (5 ^ i)) ^ 5 + 1 ∣ 1 + p ^ e := by
      have hodd : Odd (5 ^ d) := Odd.pow (by decide)
      have := hodd.nat_add_dvd_pow_add_pow (((p ^ m) ^ (5 ^ i)) ^ 5) 1
      rw [one_pow] at this
      have heq : 1 + p ^ e = (((p ^ m) ^ 5 ^ i) ^ 5) ^ 5 ^ d + 1 := by
        rw [add_comm, hm, hd, ← pow_mul, ← pow_mul, ← pow_mul]
        congr 2
        rw [pow_add, pow_succ]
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
    have h6 : (((p : ZMod (r i)) ^ m) ^ 5 ^ i) ^ 5 = -1 := by linear_combination h0
    have h7 : ((p : ZMod (r i)) ^ m) ^ 5 ^ (i + 1 + d) =
        ((((p : ZMod (r i)) ^ m) ^ 5 ^ i) ^ 5) ^ 5 ^ d := by
      rw [← pow_mul, ← pow_mul, ← pow_mul, pow_add, pow_succ]
      ring
    rw [h7, h6, (Odd.pow (by decide : Odd 5)).neg_one_pow]
    ring
  have hsub : (Finset.range v).image r ⊆ (1 + p ^ e).primeFactors.filter (fun q => q % 5 = 1) := by
    intro q hq
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hq
    exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨(hr i).1,
      hdvd i (Finset.mem_range.mp hi), by positivity⟩, hmod i⟩
  have hinj : Set.InjOn r (Finset.range v) := by
    intro i _ j _ hij
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact hsep i j h hij
    · exact hsep j i h hij.symm
  calc v = ((Finset.range v).image r).card := by rw [Finset.card_image_of_injOn hinj, Finset.card_range]
    _ ≤ _ := Finset.card_le_card hsub

