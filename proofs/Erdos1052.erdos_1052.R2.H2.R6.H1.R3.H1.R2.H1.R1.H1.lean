import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R6_H1_R3_H1_R2_H1_R1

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

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R6_H1_R3_H1_R2_H1_R1.H1 := by
  intro c b S hc hS h
  have hdec : DecidablePred
      (fun p => ∀ q ∈ S, q < p → ∀ r : ℕ, r.Prime → r ∣ 1 + p → r ∣ 1 + q → r = 2) :=
    fun _ => Classical.propDecidable _
  refine ⟨S.filter (fun p => ∀ q ∈ S, q < p → ∀ r : ℕ, r.Prime → r ∣ 1 + p → r ∣ 1 + q → r = 2),
    Finset.filter_subset _ _, ?_, ?_⟩
  swap
  · intro p hp q hq hpq r hr h1 h2
    obtain ⟨hpS, hpg⟩ := Finset.mem_filter.mp hp
    obtain ⟨hqS, hqg⟩ := Finset.mem_filter.mp hq
    rcases lt_or_gt_of_ne hpq with hlt | hlt
    · exact hqg p hpS hlt r hr h2 h1
    · exact hpg q hqS hlt r hr h1 h2
  have hM : 0 < 2 ^ b * c := by positivity
  obtain ⟨B, hB⟩ : ∃ B : ℕ → Finset ℕ, ∀ r x, x ∈ B r ↔
      (x ∈ S ∧ r ∣ x + 1) ∧ ∃ q, (q ∈ S ∧ r ∣ q + 1) ∧ q < x := by
    classical
    exact ⟨fun r => (S.filter fun p => r ∣ p + 1).filter
      (fun p => ∃ q ∈ S.filter (fun p => r ∣ p + 1), q < p), fun r x => by simp⟩
  have hBr : ∀ r, r.Prime → r ≠ 2 → (B r).card ≤ c.factorization r := by
    intro r hr hr2
    have hcore := prime_count_core r (2 ^ b * c) S hr hM hS h
    have hf : (2 ^ b * c).factorization r = c.factorization r := by
      rw [Nat.factorization_mul (by positivity) hc.ne', Finsupp.add_apply, Nat.factorization_pow,
        Finsupp.smul_apply, Nat.prime_two.factorization, Finsupp.single_apply, if_neg (Ne.symm hr2)]
      simp
    rw [hf] at hcore
    have hBA : B r ⊆ S.filter fun p => r ∣ p + 1 := fun x hx =>
      Finset.mem_filter.mpr ((hB r x).mp hx).1
    rcases (S.filter fun p => r ∣ p + 1).eq_empty_or_nonempty with hA | hA
    · have := Finset.card_le_card hBA
      rw [hA, Finset.card_empty] at this
      omega
    · have hlt : (B r).card < (S.filter fun p => r ∣ p + 1).card := by
        apply Finset.card_lt_card
        refine ⟨hBA, fun hsub => ?_⟩
        have hm := (hB r _).mp (hsub ((S.filter fun p => r ∣ p + 1).min'_mem hA))
        obtain ⟨_, q, hq, hqlt⟩ := hm
        exact absurd ((S.filter fun p => r ∣ p + 1).min'_le q (Finset.mem_filter.mpr hq))
          (not_le.mpr hqlt)
      omega
  have hsub : S.filter (fun p => ¬ ∀ q ∈ S, q < p → ∀ r : ℕ, r.Prime → r ∣ 1 + p → r ∣ 1 + q → r = 2)
      ⊆ (c.primeFactors.filter (· ≠ 2)).biUnion B := by
    intro p hp
    obtain ⟨hpS, hpg⟩ := Finset.mem_filter.mp hp
    simp only [not_forall] at hpg
    obtain ⟨q, hqS, hqp, r, hr, h1, h2, hr2⟩ := hpg
    have hpB : p ∈ B r :=
      (hB r p).mpr ⟨⟨hpS, by rwa [add_comm]⟩, q, ⟨hqS, by rwa [add_comm]⟩, hqp⟩
    have hrc : r ∈ c.primeFactors.filter (· ≠ 2) := by
      have h3 := hBr r hr hr2
      have h4 : 0 < (B r).card := Finset.card_pos.mpr ⟨p, hpB⟩
      refine Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hr, ?_, hc.ne'⟩, hr2⟩
      exact (hr.dvd_iff_one_le_factorization hc.ne').mpr (by omega)
    exact Finset.mem_biUnion.mpr ⟨r, hrc, hpB⟩
  have hsum : ∑ r ∈ c.primeFactors, c.factorization r ≤ c := by
    have h1 : ∏ r ∈ c.primeFactors, 2 ^ c.factorization r ≤
        ∏ r ∈ c.primeFactors, r ^ c.factorization r :=
      Finset.prod_le_prod (fun _ _ => by positivity)
        (fun r hr => Nat.pow_le_pow_left (Nat.prime_of_mem_primeFactors hr).two_le _)
    have h2 := Nat.prod_factorization_pow_eq_self hc.ne'
    rw [Finsupp.prod, Nat.support_factorization] at h2
    rw [Finset.prod_pow_eq_pow_sum, h2] at h1
    have := Nat.lt_two_pow_self (n := ∑ r ∈ c.primeFactors, c.factorization r)
    omega
  have hcard := Finset.card_filter_add_card_filter_not
    (s := S) (fun p => ∀ q ∈ S, q < p → ∀ r : ℕ, r.Prime → r ∣ 1 + p → r ∣ 1 + q → r = 2)
  rw [← hcard]
  gcongr
  calc _ ≤ ((c.primeFactors.filter (· ≠ 2)).biUnion B).card := Finset.card_le_card hsub
    _ ≤ ∑ r ∈ c.primeFactors.filter (· ≠ 2), (B r).card := Finset.card_biUnion_le
    _ ≤ ∑ r ∈ c.primeFactors.filter (· ≠ 2), c.factorization r :=
        Finset.sum_le_sum (fun r hr => hBr r (Nat.prime_of_mem_primeFactors
          (Finset.mem_filter.mp hr).1) (Finset.mem_filter.mp hr).2)
    _ ≤ ∑ r ∈ c.primeFactors, c.factorization r :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ ≤ c := hsum
