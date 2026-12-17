import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1_H3_R1_H1_R2_H1_R1

open scoped Classical

private theorem prim_aux (q a : ℕ) (hq : q.Prime) (hq3 : 3 < q) (ha : Odd a) (hqa : q ∣ a) :
    ∃ p : ℕ, p.Prime ∧ p ∣ 2 ^ a + 1 ∧ orderOf (2 : ZMod p) = 2 * q := by
  have hq2 : q % 2 = 1 := by
    rcases Nat.even_or_odd q with h | h
    · obtain ⟨t, ht⟩ := h
      have := hq.eq_one_or_self_of_dvd 2 ⟨t, by omega⟩; omega
    · obtain ⟨t, ht⟩ := h; omega
  have hq3' : q % 3 ≠ 0 := by
    intro h0
    have := hq.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0); omega
  have hqodd : Odd q := Nat.odd_iff.mpr hq2
  set n := 2 ^ q + 1 with hn
  have h3n : 3 ∣ n := by
    have := Odd.nat_add_dvd_pow_add_pow 2 1 hqodd
    simpa using this
  have h9n : ¬ 9 ∣ n := by
    intro h9
    have e : 2 ^ q = (2 ^ 6) ^ (q / 6) * 2 ^ (q % 6) := by
      rw [← pow_mul, ← pow_add, Nat.div_add_mod]
    have h64 : (2 ^ 6) ^ (q / 6) % 9 = 1 := by
      rw [Nat.pow_mod]; norm_num
    have hr : q % 6 = 1 ∨ q % 6 = 5 := by omega
    have hmod : n % 9 = (2 ^ (q % 6) + 1) % 9 := by
      rw [hn, e, Nat.add_mod, Nat.mul_mod, h64, one_mul, Nat.mod_mod, ← Nat.add_mod]
    have := Nat.mod_eq_zero_of_dvd h9
    rcases hr with hr | hr <;> rw [hr] at hmod <;> norm_num at hmod <;> omega
  have hn33 : 33 ≤ n := by
    have : 2 ^ 5 ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  obtain ⟨m, hm⟩ := h3n
  have hm3 : ¬ 3 ∣ m := by
    rintro ⟨t, rfl⟩; exact h9n ⟨t, by rw [hm]; ring⟩
  have hm1 : m ≠ 1 := by omega
  set p := m.minFac
  have hp : p.Prime := Nat.minFac_prime hm1
  have hpm : p ∣ m := Nat.minFac_dvd m
  have hpn : p ∣ n := hm ▸ dvd_mul_of_dvd_right hpm 3
  have hp3 : p ≠ 3 := fun h => hm3 (h ▸ hpm)
  have hp2 : p ≠ 2 := by
    intro h
    have h2n : 2 ∣ n := h ▸ hpn
    have : 2 ∣ 2 ^ q := dvd_pow_self 2 (by omega)
    omega
  have hp5 : 5 ≤ p := by
    have := hp.two_le
    rcases (show p = 2 ∨ p = 3 ∨ p = 4 ∨ 5 ≤ p by omega) with h | h | h | h
    · exact absurd h hp2
    · exact absurd h hp3
    · exact absurd (h ▸ hp) (by decide)
    · exact h
  have := Fact.mk hp
  have : Fact (2 < p) := ⟨by omega⟩
  have hpow : (2 : ZMod p) ^ q = -1 := by
    have h0 := (ZMod.natCast_eq_zero_iff n p).mpr hpn
    rw [hn] at h0; push_cast at h0
    linear_combination h0
  have hdvd : orderOf (2 : ZMod p) ∣ 2 * q := by
    apply orderOf_dvd_of_pow_eq_one
    rw [pow_mul', hpow]; norm_num
  have hnq : ¬ orderOf (2 : ZMod p) ∣ q := by
    intro h
    have := orderOf_dvd_iff_pow_eq_one.mp h
    rw [hpow] at this
    exact ZMod.neg_one_ne_one this
  have hn2 : orderOf (2 : ZMod p) ≠ 2 := by
    intro h
    have h2 := pow_orderOf_eq_one (2 : ZMod p)
    rw [h] at h2
    have h4 : ((4 : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      push_cast; rw [← h2]; norm_num
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h4
    omega
  refine ⟨p, hp, ?_, ?_⟩
  · obtain ⟨k, rfl⟩ := hqa
    have hk : Odd k := (Nat.odd_mul.mp ha).2
    have := Odd.nat_add_dvd_pow_add_pow (2 ^ q) 1 hk
    rw [one_pow, ← pow_mul] at this
    exact hpn.trans this
  · obtain ⟨d1, d2, hd1, hd2, hd⟩ := Nat.dvd_mul.mp hdvd
    rcases (Nat.dvd_prime Nat.prime_two).mp hd1 with h1 | h1 <;>
      rcases (Nat.dvd_prime hq).mp hd2 with h2 | h2 <;> rw [h1, h2] at hd
    · exact (hnq (by rw [← hd]; simp)).elim
    · exact (hnq (by rw [← hd]; simp)).elim
    · exact (hn2 (by rw [← hd])).elim
    · exact hd.symm

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1_H3_R1_H1_R2_H1_R1.H1 := by
  intro a ha
  have ha0 : a ≠ 0 := by rintro rfl; simp at ha
  set Q := a.primeFactors.filter (fun q => 3 < q)
  set T := (2 ^ a + 1).primeFactors.filter fun p =>
        ∃ q : ℕ, q.Prime ∧ 3 < q ∧ orderOf (2 : ZMod p) = 2 * q
  have hsub : (2 * a).primeFactors ⊆ insert 2 (insert 3 Q) := by
    intro r hr
    rw [Nat.primeFactors_mul (by norm_num) ha0, Finset.mem_union] at hr
    rcases hr with hr | hr
    · rw [Nat.Prime.primeFactors Nat.prime_two] at hr
      simp at hr; simp [hr]
    · have hrp := Nat.prime_of_mem_primeFactors hr
      have hr2 : r ≠ 2 := by
        rintro rfl
        have := Nat.dvd_of_mem_primeFactors hr
        exact (Nat.not_even_iff_odd.mpr ha) (even_iff_two_dvd.mpr this)
      have := hrp.two_le
      rcases (show r = 2 ∨ r = 3 ∨ 3 < r by omega) with h | h | h
      · exact absurd h hr2
      · simp [h]
      · simp [Q, hr, h]
  choose! φ hφp hφd hφo using fun q (hq : q ∈ Q) =>
    prim_aux q a (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1)
      (Finset.mem_filter.mp hq).2 ha (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hq).1)
  have hQT : Q.card ≤ T.card := by
    apply Finset.card_le_card_of_injOn φ
    · intro q hq
      have hq' : q ∈ Q := hq
      simp only [T, Finset.coe_filter]
      refine ⟨Nat.mem_primeFactors.mpr ⟨hφp q hq', hφd q hq', by positivity⟩, q,
        Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq').1, (Finset.mem_filter.mp hq').2,
        hφo q hq'⟩
    · intro x hx y hy h
      have h1 := hφo x hx
      have h2 := hφo y hy
      rw [h] at h1
      omega
  calc (2 * a).primeFactors.card ≤ (insert 2 (insert 3 Q)).card := Finset.card_le_card hsub
    _ ≤ (insert 3 Q).card + 1 := Finset.card_insert_le _ _
    _ ≤ Q.card + 1 + 1 := by have := Finset.card_insert_le 3 Q; omega
    _ ≤ 2 + T.card := by omega
