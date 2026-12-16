import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R11_H2_R1_H1_R2_H2_R1

private theorem prime_count_core (d M : ℕ) (S : Finset ℕ) (hd : d.Prime) (hM : 0 < M)
    (hS : ∀ p ∈ S, p.Prime) (h : ∏ p ∈ S, (1 + p) ∣ M * ∏ p ∈ S, p) :
    (S.filter fun p => d ∣ p + 1).card ≤ M.factorization d + 1 := by
  have h1 : d ^ (S.filter fun p => d ∣ p + 1).card ∣ ∏ p ∈ S, (1 + p) := by
    rw [← Finset.prod_filter_mul_prod_filter_not S (fun p => d ∣ p + 1), ← Finset.prod_const]
    exact Dvd.dvd.mul_right (Finset.prod_dvd_prod_of_dvd _ _ fun q hq => by
      rw [add_comm]; exact (Finset.mem_filter.mp hq).2) _
  have hR : Nat.Coprime (d ^ (S.filter fun p => d ∣ p + 1).card) (∏ p ∈ S.erase d, p) :=
    Nat.Coprime.pow_left _ (Nat.Coprime.prod_right fun p hp =>
      (Nat.coprime_primes hd (hS p (Finset.mem_of_mem_erase hp))).mpr
        (Finset.ne_of_mem_erase hp).symm)
  have h2 : ∏ p ∈ S, p ∣ d * ∏ p ∈ S.erase d, p := by
    by_cases h3 : d ∈ S
    · rw [Finset.mul_prod_erase S (fun p => p) h3]
    · rw [Finset.erase_eq_of_notMem h3]; exact Dvd.intro_left d rfl
  have h4 : d ^ (S.filter fun p => d ∣ p + 1).card ∣ (M * d) * ∏ p ∈ S.erase d, p :=
    h1.trans (h.trans (by rw [mul_assoc]; exact Nat.mul_dvd_mul_left M h2))
  have h5 := hR.dvd_of_dvd_mul_right h4
  rw [hd.pow_dvd_iff_le_factorization (Nat.mul_ne_zero hM.ne' hd.ne_zero),
    Nat.factorization_mul hM.ne' hd.ne_zero, Finsupp.add_apply, hd.factorization_self] at h5
  exact h5

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H2_R1_H1_R2_H2_R1.H2 := by
  intro c a L S T hc hL hS hT h
  have hsub : S.filter (fun q => ∃ r ∈ T, r ∣ 1 + q) ⊆
      T.biUnion (fun r => S.filter (fun q => r ∣ q + 1)) := by
    intro q hq
    obtain ⟨hqS, r, hr, hrq⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_biUnion.mpr ⟨r, hr, Finset.mem_filter.mpr ⟨hqS, by rwa [add_comm]⟩⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  calc ∑ r ∈ T, (S.filter (fun q => r ∣ q + 1)).card ≤ ∑ _r ∈ T, 1 := by
        apply Finset.sum_le_sum
        intro r hr
        obtain ⟨hrp, hcr, h2r⟩ := hT r hr
        have hcount := prime_count_core r _ S hrp (by positivity) hS (Dvd.intro_left L h)
        have hnd : ¬ r ∣ 2 * (2 ^ a * c) := by
          intro hdv
          rcases (Nat.Prime.dvd_mul hrp).mp hdv with h2 | h2
          · exact absurd (Nat.le_of_dvd (by norm_num) h2) (by omega)
          rcases (Nat.Prime.dvd_mul hrp).mp h2 with h3 | h3
          · exact absurd (Nat.le_of_dvd (by norm_num) (hrp.dvd_of_dvd_pow h3)) (by omega)
          · exact absurd (Nat.le_of_dvd hc h3) (by omega)
        rw [Nat.factorization_eq_zero_of_not_dvd hnd] at hcount
        exact hcount
    _ = T.card := by simp
