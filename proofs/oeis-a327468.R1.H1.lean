import OMAReductions.R_oeis_a327468_R1

theorem OMA.solution : OMA.R_oeis_a327468_R1.H1 := by
  refine Set.infinite_of_injective_forall_mem (Nat.pow_right_injective (by simp : 2 ≤ 3)) fun j => ⟨by simp, ?_⟩
  have := Fact.mk Nat.prime_three
  have := padicValNat.pow_add_pow (p := 3) (x := 2) (y := 1) (by decide) (by simp) (by simp) (Odd.pow (n := j) (by decide : Odd 3))
  simp at this ⊢
  exact (padicValNat_dvd_iff_le (by simp)).2 (by omega)
