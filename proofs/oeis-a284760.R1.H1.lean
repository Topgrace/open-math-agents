import OMAReductions.R_oeis_a284760_R1

theorem OMA.solution : OMA.R_oeis_a284760_R1.H1 := by
  intro n hn h
  have h2 := ((by omega : 2 ∣ n).trans (dvd_pow_self n four_ne_zero)).trans (Nat.dvd_of_mod_eq_zero h)
  obtain ⟨_ | k, rfl⟩ : ∃ k, n = 4 * k + 2 := ⟨n / 4, by omega⟩
  · simp at h2
  have (m e) (he : e ≠ 0) : (∑ i ∈ Finset.Ico 1 (4*m+2), i^e) % 2 = 1 := by
    induction m with
    | zero => simp
    | succ m ih =>
      simp only [mul_add, Finset.sum_Ico_succ_top, Nat.le_add_left]
      simp [Finset.sum_Ico_succ_top, Nat.add_mod, Nat.pow_mod, Nat.mul_mod, he] at ih ⊢
      omega
  have := this (k+1) _ (by omega : 4*(k+1)+2-2 ≠ 0)
  omega
