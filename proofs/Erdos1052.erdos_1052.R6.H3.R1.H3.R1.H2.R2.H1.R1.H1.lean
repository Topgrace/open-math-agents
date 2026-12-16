import OMAReductions.R_Erdos1052_erdos_1052_R6_H3_R1_H3_R1_H2_R2_H1_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R6_H3_R1_H3_R1_H2_R2_H1_R1.H1 := by
  intro x q hx hxe hq hxq
  have hqo : Odd q := hq.odd_of_ne_two (by omega)
  have hdvd : x + 1 ∣ x ^ q + 1 := by
    have := hqo.nat_add_dvd_pow_add_pow x 1
    simpa using this
  obtain ⟨Φ, hΦ⟩ := hdvd
  have hΦZ : (Φ : ℤ) = ∑ i ∈ Finset.range q, (-(x : ℤ)) ^ i := by
    have hg := geom_sum_mul (-(x : ℤ)) q
    rw [hqo.neg_pow] at hg
    have h0 := congrArg (Nat.cast : ℕ → ℤ) hΦ
    push_cast at h0
    have h1 : ((x : ℤ) + 1) * Φ = ((x : ℤ) + 1) * ∑ i ∈ Finset.range q, (-(x : ℤ)) ^ i := by
      linear_combination -h0 + hg
    exact mul_left_cancel₀ (by positivity) h1
  have hΦ0 : Φ ≠ 0 := by
    rintro rfl; rw [mul_zero] at hΦ; omega
  have hmod : Φ % (2 * x) ≠ 1 := by
    intro h1
    obtain ⟨y, hy⟩ := hxe
    obtain ⟨n, hn⟩ : ∃ n, q = n + 2 := ⟨q - 2, by omega⟩
    have hsplit : ∑ i ∈ Finset.range q, (-(x : ℤ)) ^ i =
        1 - x + (x : ℤ) ^ 2 * ∑ i ∈ Finset.range n, (-(x : ℤ)) ^ i := by
      rw [hn, Finset.sum_range_succ', Finset.sum_range_succ', Finset.mul_sum]
      have : ∀ i ∈ Finset.range n, (-(x : ℤ)) ^ (i + 1 + 1) = (x : ℤ) ^ 2 * (-(x : ℤ)) ^ i :=
        fun i _ => by ring
      rw [Finset.sum_congr rfl this]; ring
    have hdm := Nat.div_add_mod Φ (2 * x)
    rw [h1] at hdm
    set S := ∑ i ∈ Finset.range n, (-(x : ℤ)) ^ i
    set k : ℕ := Φ / (2 * x)
    have hdmZ : (2 : ℤ) * x * k + 1 = Φ := by exact_mod_cast hdm
    have h2 : (x : ℤ) * ((x : ℤ) * S - 1 - 2 * k) = 0 := by
      linear_combination -hΦZ - hsplit - hdmZ
    rcases mul_eq_zero.mp h2 with h3 | h3
    · have : x = 0 := by exact_mod_cast h3
      omega
    · have hyZ : (x : ℤ) = y + y := by exact_mod_cast hy
      rw [hyZ] at h3
      have h4 : (2 : ℤ) * (y * S - k) = 1 := by linear_combination h3
      omega
  have hex : ∃ p, p.Prime ∧ p ∣ Φ ∧ p % (2 * x) ≠ 1 := by
    by_contra hcon
    have hall : ∀ p ∈ Φ.primeFactorsList, p % (2 * x) = 1 := fun p hp => by
      by_contra hne
      exact hcon ⟨p, Nat.prime_of_mem_primeFactorsList hp, Nat.dvd_of_mem_primeFactorsList hp, hne⟩
    have key : ∀ l : List ℕ, (∀ p ∈ l, p % (2 * x) = 1) → l.prod % (2 * x) = 1 := by
      intro l
      induction l with
      | nil => intro _; simp; exact Nat.mod_eq_of_lt (by omega)
      | cons a l ih =>
        intro h
        rw [List.prod_cons, Nat.mul_mod, h a (by simp), ih (fun p hp => h p (by simp [hp]))]
        simp; exact Nat.mod_eq_of_lt (by omega)
    exact hmod (Nat.prod_primeFactorsList hΦ0 ▸ key _ hall)
  obtain ⟨p, hp, hpΦ, hpmod⟩ := hex
  have hpx : p ∣ x ^ q + 1 := hpΦ.trans ⟨x + 1, by rw [hΦ, mul_comm]⟩
  refine ⟨p, hp, hpx, hpmod, ?_⟩
  by_contra hlt
  replace hlt : p < q := Nat.lt_of_not_le hlt
  have := Fact.mk hp
  have hx0 : (x : ZMod p) ≠ 0 := by
    intro h
    rw [ZMod.natCast_eq_zero_iff] at h
    have : p ∣ 1 := (Nat.dvd_add_right (dvd_pow h hq.ne_zero)).mp hpx
    exact hp.one_lt.ne' (Nat.dvd_one.mp this)
  have h1 : (x : ZMod p) ^ q = -1 := by
    have h0 := (ZMod.natCast_eq_zero_iff (x ^ q + 1) p).mpr hpx
    push_cast at h0
    linear_combination h0
  have h2 : (x : ZMod p) ^ (2 * q) = 1 := by
    rw [mul_comm, pow_mul, h1]; norm_num
  have h3 : (x : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hx0
  have hg := pow_gcd_eq_one.mpr ⟨h3, h2⟩
  have hgd : Nat.gcd (p - 1) (2 * q) ∣ 2 := by
    obtain ⟨a, b, ha, hb, hab⟩ := Nat.dvd_mul.mp (Nat.gcd_dvd_right (p - 1) (2 * q))
    rcases (Nat.dvd_prime hq).mp hb with hb1 | hbq
    · rw [← hab, hb1, mul_one]; exact ha
    · exfalso
      rw [hbq] at hab
      have : q ∣ p - 1 := (Dvd.intro_left a hab).trans (Nat.gcd_dvd_left _ _)
      have := Nat.le_of_dvd (by have := hp.two_le; omega) this
      omega
  obtain ⟨c, hc⟩ := hgd
  have h4 : (x : ZMod p) * x = 1 := by
    rw [← pow_two, hc, pow_mul, hg, one_pow]
  rcases mul_self_eq_one_iff.mp h4 with h5 | h5
  · rw [h5, one_pow] at h1
    have h6 : ((2 : ℕ) : ZMod p) = 0 := by push_cast; linear_combination h1
    rw [ZMod.natCast_eq_zero_iff] at h6
    have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h6
    subst hp2
    obtain ⟨y, hy⟩ := hxe
    have : 2 ∣ x ^ q := dvd_pow ⟨y, by omega⟩ hq.ne_zero
    have : 2 ∣ 1 := (Nat.dvd_add_right this).mp hpx
    omega
  · have hΦp := (ZMod.natCast_eq_zero_iff Φ p).mpr hpΦ
    have hΦc := congrArg (Int.cast : ℤ → ZMod p) hΦZ
    push_cast at hΦc
    rw [h5, neg_neg] at hΦc
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hΦc
    rw [hΦc] at hΦp
    rw [ZMod.natCast_eq_zero_iff] at hΦp
    have := (Nat.prime_dvd_prime_iff_eq hp hq).mp hΦp
    omega
