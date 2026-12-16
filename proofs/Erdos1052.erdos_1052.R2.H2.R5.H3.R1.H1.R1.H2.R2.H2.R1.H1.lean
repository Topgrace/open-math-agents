import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R5_H3_R1_H1_R1_H2_R2_H2_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H3_R1_H1_R1_H2_R2_H2_R1.H1 := by
  intro n hn P hP
  have key : ∀ k, ∀ P : Finset ℕ, P.card = k → (∀ p ∈ P, p.Prime) → ∃ A ⊆ P,
      P.card ≤ 2 * A.card + 1 ∧ (∏ p ∈ A, p) * (∏ p ∈ A, p) ≤ ∏ p ∈ P, p := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro P hk hpr
      by_cases hsmall : P.card ≤ 1
      · refine ⟨∅, Finset.empty_subset _, by simpa using hsmall, ?_⟩
        rw [Finset.prod_empty, mul_one]
        exact Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun p hp => (hpr p hp).ne_zero)
      have hne : P.Nonempty := Finset.card_pos.mp (by omega)
      set a := P.min' hne
      have haP : a ∈ P := P.min'_mem hne
      have hne' : (P.erase a).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem haP]; omega)
      set b := (P.erase a).max' hne'
      have hbP : b ∈ P.erase a := (P.erase a).max'_mem hne'
      have hab : a ≤ b := P.min'_le b (Finset.mem_of_mem_erase hbP)
      set P' := (P.erase a).erase b
      have hcard : P'.card = k - 2 := by
        rw [Finset.card_erase_of_mem hbP, Finset.card_erase_of_mem haP]; omega
      obtain ⟨A', hA'P', hcA', hpA'⟩ := ih (k - 2) (by omega) P' hcard
        fun p hp => hpr p (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp))
      have haA' : a ∉ A' := fun h => by
        have := hA'P' h
        simp [P'] at this
      refine ⟨insert a A', Finset.insert_subset haP
        (hA'P'.trans ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))), ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem haA']; omega
      · rw [Finset.prod_insert haA', ← Finset.mul_prod_erase P _ haP,
          ← Finset.mul_prod_erase (P.erase a) _ hbP]
        calc (a * ∏ p ∈ A', p) * (a * ∏ p ∈ A', p)
            = (a * a) * ((∏ p ∈ A', p) * ∏ p ∈ A', p) := by ring
          _ ≤ (a * b) * ∏ p ∈ P', p := Nat.mul_le_mul (Nat.mul_le_mul_left a hab) hpA'
          _ = a * (b * ∏ p ∈ P', p) := by ring
  have hpr : ∀ p ∈ P, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hP hp)
  obtain ⟨A, hAP, hcard, hle⟩ := key _ P rfl hpr
  have hdvdP : ∏ p ∈ P, p ∣ n :=
    (Finset.prod_dvd_prod_of_subset _ _ _ hP).trans (Nat.prod_primeFactors_dvd n)
  refine ⟨∏ p ∈ A, p, (Finset.prod_dvd_prod_of_subset _ _ _ hAP).trans hdvdP,
    hle.trans (Nat.le_of_dvd hn hdvdP), ?_⟩
  rw [Nat.primeFactors_prod fun p hp => hpr p (hAP hp), Finset.inter_eq_right.mpr hAP]
  exact hcard
