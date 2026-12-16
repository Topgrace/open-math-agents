import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H3_R1_H1_R1_H1_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H3_R1_H1_R1_H1_R1.H3 := by
  intro n x s hs
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (show Nat.gcd s (1 + x ^ 2) ≠ 1 by omega)
  have hps : p ∣ s := hpd.trans (Nat.gcd_dvd_left _ _)
  have hpx : p ∣ 1 + x ^ 2 := hpd.trans (Nat.gcd_dvd_right _ _)
  refine ⟨p, hp, ?_, hps, hpx⟩
  have hp2 : p ≠ 2 := by
    obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp hps
    obtain ⟨hq1, hq2, _⟩ := Finset.mem_filter.mp hq
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq1
    rw [(Nat.prime_dvd_prime_iff_eq hp hqp).mp hpq]
    exact hq2
  have := Fact.mk hp
  have h3 : p % 4 ≠ 3 := by
    apply ZMod.mod_four_ne_three_of_sq_eq_neg_one (y := (x : ZMod p))
    rw [← ZMod.natCast_eq_zero_iff] at hpx
    push_cast at hpx
    linear_combination hpx
  have h4 := hp.eq_one_or_self_of_dvd 2
  have : p % 2 = 1 := (hp.eq_two_or_odd).resolve_left hp2
  omega
