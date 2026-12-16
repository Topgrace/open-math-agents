import OMAReductions.R_Erdos1052_erdos_1052_R6_H2_R3_H2_R1_H3_R2_H1_R1

private theorem chain_bound (r k : ℕ) (hr : r.Prime) (hr2 : r ≠ 2)
    (h : ∀ j ≤ k, (2 ^ j * (r - 1) + 1).Prime) : k < r - 1 := by
  by_contra hk
  replace hk : r - 1 ≤ k := Nat.le_of_not_lt hk
  have hN := h (r - 1) hk
  have := Fact.mk hr
  have h2 : (2 : ZMod r) ≠ 0 := by
    intro h0
    have : ((2 : ℕ) : ZMod r) = 0 := by exact_mod_cast h0
    rw [ZMod.natCast_eq_zero_iff] at this
    exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp this)
  have hdvd : r ∣ 2 ^ (r - 1) * (r - 1) + 1 := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast [Nat.cast_sub hr.one_le]
    rw [ZMod.pow_card_sub_one_eq_one h2, ZMod.natCast_self]
    ring
  rcases hN.eq_one_or_self_of_dvd r hdvd with h1 | h1
  · exact hr.one_lt.ne' h1
  · have h3 : 2 ≤ 2 ^ (r - 1) := by
      have := Nat.one_lt_two_pow (n := r - 1) (by have := hr.two_le; omega)
      omega
    have := hr.two_le
    have h4 : 2 * (r - 1) ≤ 2 ^ (r - 1) * (r - 1) := Nat.mul_le_mul_right _ h3
    omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R6_H2_R3_H2_R1_H3_R2_H1_R1.H2 := by
  intro M
  refine ⟨(M + 1) * (M + 1), fun S hS hM => ?_⟩
  have key : ∀ n, ∀ p ∈ S, p ≤ n → ∃ r k, r ≤ M ∧ r.Prime ∧ r ≠ 2 ∧
      p = 2 ^ k * (r - 1) + 1 ∧ ∀ j ≤ k, (2 ^ j * (r - 1) + 1).Prime := by
    intro n
    induction n with
    | zero => intro p hp hp0; exact absurd (hS p hp).1.two_le (by omega)
    | succ n ih =>
      intro p hp hpn
      obtain ⟨hpp, hpo⟩ := hS p hp
      by_cases hpM : p ≤ M
      · refine ⟨p, 0, hpM, hpp, fun h => by subst h; exact absurd hpo (by decide), ?_, ?_⟩
        · have := hpp.one_le; simp; omega
        · intro j hj
          have : j = 0 := by omega
          subst this
          have := hpp.one_le
          simpa [Nat.sub_add_cancel this] using hpp
      · have hq : (p + 1) / 2 ∈ S := by
          by_contra hq; exact hpM (hM p hp hq)
        obtain ⟨m, rfl⟩ := hpo
        have hp3 := hpp.two_le
        obtain ⟨r, k, hrM, hr, hr2, hqe, hall⟩ := ih ((2 * m + 1 + 1) / 2) hq (by omega)
        have hq' : (2 * m + 1 + 1) / 2 = m + 1 := by omega
        rw [hq'] at hqe
        refine ⟨r, k + 1, hrM, hr, hr2, ?_, ?_⟩
        · rw [pow_succ]; have := hr.one_le
          have : 2 * m + 1 = 2 * (m + 1) - 1 := by omega
          rw [this, hqe]
          have h5 : 1 ≤ 2 ^ k * (r - 1) + 1 := by omega
          have h6 : 2 * (2 ^ k * (r - 1) + 1) - 1 = 2 * (2 ^ k * (r - 1)) + 1 := by omega
          rw [h6]; ring
        · intro j hj
          rcases Nat.lt_or_ge j (k + 1) with hj' | hj'
          · exact hall j (by omega)
          · have : j = k + 1 := by omega
            subst this
            have : 2 ^ (k + 1) * (r - 1) + 1 = 2 * m + 1 := by
              rw [pow_succ]
              have h7 : 2 * m + 1 = 2 * (m + 1) - 1 := by omega
              rw [h7, hqe]
              have h6 : 2 * (2 ^ k * (r - 1) + 1) - 1 = 2 * (2 ^ k * (r - 1)) + 1 := by omega
              rw [h6]; ring
            rw [this]; exact hpp
  have hsub : S ⊆ (Finset.range (M + 1) ×ˢ Finset.range (M + 1)).image
      (fun x : ℕ × ℕ => 2 ^ x.2 * (x.1 - 1) + 1) := by
    intro p hp
    obtain ⟨r, k, hrM, hr, hr2, hpe, hall⟩ := key p p hp le_rfl
    have hk := chain_bound r k hr hr2 hall
    exact Finset.mem_image.mpr ⟨(r, k), Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, hpe.symm⟩
  calc S.card ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_image_le
    _ = (M + 1) * (M + 1) := by simp
