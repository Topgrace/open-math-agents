import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R7_H2_R1_H2_R2_H2_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H2_R1_H2_R2_H2_R1.H1 := by
  intro b u T hu hT h F
  have hmemF : ∀ q ∈ F, q.Prime ∧ q ∣ u ∧ ¬ q ∣ 5 * b := fun q hq => by
    obtain ⟨hq1, hq2⟩ := Finset.mem_filter.mp hq
    exact ⟨Nat.prime_of_mem_primeFactors hq1, Nat.dvd_of_mem_primeFactors hq1, hq2⟩
  have hFT : F ⊆ T := by
    intro q hq
    obtain ⟨hqp, hqu, hq5⟩ := hmemF q hq
    have h1 : q ∣ 5 * b * ∏ p ∈ T, p := h ▸ Dvd.dvd.mul_right (Dvd.dvd.mul_left hqu 4) _
    rcases (Nat.Prime.dvd_mul hqp).mp h1 with h2 | h2
    · exact absurd h2 hq5
    · obtain ⟨p, hp, hqp'⟩ := (Prime.dvd_finsetProd_iff hqp.prime _).mp h2
      rwa [(Nat.prime_dvd_prime_iff_eq hqp (hT p hp).1).mp hqp']
  obtain ⟨d, hd⟩ : ∏ p ∈ F, p ∣ u :=
    Finset.prod_primes_dvd u (fun p hp => (hmemF p hp).1.prime) (fun p hp => (hmemF p hp).2.1)
  have hP0 : 0 < ∏ p ∈ F, p := Finset.prod_pos fun p hp => (hmemF p hp).1.pos
  have hnot : ∀ p ∈ T \ F, ¬ p ∣ u := by
    intro p hp hpu
    obtain ⟨hpT, hpF⟩ := Finset.mem_sdiff.mp hp
    exact hpF (Finset.mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨(hT p hpT).1, hpu, hu.ne'⟩, (hT p hpT).2⟩)
  have heq : 4 * d * (∏ p ∈ F, (1 + p)) * (∏ p ∈ T \ F, (1 + p)) =
      5 * b * ∏ p ∈ T \ F, p := by
    have h1 := Finset.prod_sdiff hFT (f := fun p => p)
    have h2 := Finset.prod_sdiff hFT (f := fun p => 1 + p)
    apply Nat.eq_of_mul_eq_mul_left hP0
    calc (∏ p ∈ F, p) * (4 * d * (∏ p ∈ F, (1 + p)) * (∏ p ∈ T \ F, (1 + p)))
        = 4 * u * ∏ p ∈ T, (1 + p) := by rw [hd, ← h2]; ring
      _ = 5 * b * ∏ p ∈ T, p := h
      _ = (∏ p ∈ F, p) * (5 * b * ∏ p ∈ T \ F, p) := by rw [← h1]; ring
  refine ⟨hFT, d, ?_, by rw [hd, mul_comm], hnot, heq⟩
  have hcop : Nat.Coprime d (∏ p ∈ T \ F, p) := Nat.Coprime.prod_right fun p hp =>
    ((Nat.Prime.coprime_iff_not_dvd (hT p (Finset.mem_sdiff.mp hp).1).1).mpr
      fun hpd => hnot p hp (by rw [hd]; exact Dvd.dvd.mul_left hpd _)).symm
  exact hcop.dvd_of_dvd_mul_right
    ⟨4 * (∏ p ∈ F, (1 + p)) * (∏ p ∈ T \ F, (1 + p)), by rw [← heq]; ring⟩
