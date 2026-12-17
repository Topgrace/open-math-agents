import OMAReductions.R_Erdos1052_erdos_1052_R5_H2_R2_H1_R1_H3_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R5_H2_R2_H1_R1_H3_R1.H1 := by
  intro p q e hp hp2 hq hq2 hpq he
  have he0 : 0 < e := he.pos
  have hg_pos : 0 < Nat.gcd e (q - 1) := Nat.gcd_pos_of_pos_left _ he0
  have hg_odd : Odd (Nat.gcd e (q - 1)) := he.of_dvd_nat (Nat.gcd_dvd_left e (q - 1))
  generalize hgdef : Nat.gcd e (q - 1) = g at hg_pos hg_odd ⊢
  have hdvd : p + 1 ∣ 1 + p ^ e := by
    have := he.nat_add_dvd_pow_add_pow p 1
    rw [one_pow] at this
    rw [add_comm 1]
    exact this
  obtain ⟨X, hX⟩ := hdvd
  have hX0 : X ≠ 0 := by rintro rfl; simp at hX
  rw [hX, Nat.mul_div_cancel_left _ (by omega)]
  rcases eq_or_ne q p with rfl | hqp
  · have h1 : ¬ q ∣ X := fun h => by
      have h' : q ∣ 1 + q ^ e := hX ▸ Dvd.dvd.mul_left h _
      have : q ∣ 1 := (Nat.dvd_add_left (dvd_pow_self q he0.ne')).mp h'
      exact hq.one_lt.ne' (Nat.dvd_one.mp this)
    have h2 : ¬ q ∣ 1 + q ^ g := fun h => by
      have : q ∣ 1 := (Nat.dvd_add_left (dvd_pow_self q hg_pos.ne')).mp h
      exact hq.one_lt.ne' (Nat.dvd_one.mp this)
    rw [Nat.factorization_eq_zero_of_not_dvd h1, Nat.factorization_eq_zero_of_not_dvd h2, if_neg h2]
  have := Fact.mk hq
  have hpo : Odd p := hp.odd_of_ne_two hp2
  have hqo : Odd q := hq.odd_of_ne_two hq2
  have hnp1 : ¬ q ∣ p + 1 := by
    rintro ⟨m, hm⟩
    rcases m with _ | _ | m
    · omega
    · obtain ⟨s, hs⟩ := hpo; obtain ⟨t, ht⟩ := hqo; omega
    · nlinarith [hq.two_le]
  have hXf : X.factorization q = (1 + p ^ e).factorization q := by
    rw [hX, Nat.factorization_mul (by omega) hX0, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnp1, zero_add]
  rw [hXf]
  have hqg : ¬ q ∣ g := by
    intro h
    have h1 : g ∣ q - 1 := hgdef ▸ Nat.gcd_dvd_right e (q - 1)
    have h2 := Nat.le_of_dvd (by have := hq.two_le; omega) h1
    have h3 := Nat.le_of_dvd hg_pos h
    omega
  by_cases hc : q ∣ 1 + p ^ g
  · rw [if_pos hc]
    have hqp' : ¬ q ∣ p := fun h => by
      have : q ∣ 1 := (Nat.dvd_add_left (dvd_pow h hg_pos.ne')).mp hc
      exact hq.one_lt.ne' (Nat.dvd_one.mp this)
    obtain ⟨k, hk⟩ : g ∣ e := hgdef ▸ Nat.gcd_dvd_left e (q - 1)
    have hk_odd : Odd k := (Nat.odd_mul.mp (hk ▸ he)).2
    have hk0 : k ≠ 0 := by rintro rfl; omega
    have hL := padicValNat.pow_add_pow (p := q) hqo (x := p ^ g) (y := 1) (by rwa [add_comm] at hc)
      (fun h => hqp' (hq.dvd_of_dvd_pow h)) (n := k) hk_odd
    rw [one_pow, ← pow_mul, ← hk] at hL
    have hvk : padicValNat q e = padicValNat q k := by
      rw [hk, padicValNat.mul hg_pos.ne' hk0, padicValNat.eq_zero_of_not_dvd hqg, zero_add]
    rw [Nat.factorization_def _ hq, Nat.factorization_def _ hq, Nat.factorization_def _ hq,
      add_comm 1 (p ^ e), add_comm 1 (p ^ g), hL, hvk]
  · rw [if_neg hc, Nat.factorization_eq_zero_of_not_dvd hc]
    have hnot : ¬ q ∣ 1 + p ^ e := by
      intro h
      apply hc
      have hqp' : ¬ q ∣ p := fun h' => by
        have : q ∣ 1 := (Nat.dvd_add_left (dvd_pow h' he0.ne')).mp h
        exact hq.one_lt.ne' (Nat.dvd_one.mp this)
      rw [← ZMod.natCast_eq_zero_iff] at h ⊢
      push_cast at h ⊢
      have hy0 : (p : ZMod q) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
      have h1 : (-(p : ZMod q)) ^ e = 1 := by rw [he.neg_pow]; linear_combination -h
      have h2 : (-(p : ZMod q)) ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one (neg_ne_zero.mpr hy0)
      have h3 := pow_gcd_eq_one.mpr ⟨h1, h2⟩
      rw [hgdef, hg_odd.neg_pow] at h3
      linear_combination -h3
    rw [Nat.factorization_eq_zero_of_not_dvd hnot]
