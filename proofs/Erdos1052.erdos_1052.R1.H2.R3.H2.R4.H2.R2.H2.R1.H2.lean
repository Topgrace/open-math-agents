import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R4_H2_R2_H2_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R4_H2_R2_H2_R1.H2 := by
  intro v k hv
  have hv' : ∀ i j : ℕ, i < 2 * k → j < 2 * k → v i = v j → i = j := by
    intro i j hi hj he
    rcases Nat.lt_trichotomy i j with h | h | h
    · exact absurd he (hv i j h hj)
    · exact h
    · exact absurd he.symm (hv j i h hi)
  let e : ℕ → ℕ := fun j => v (2 * j)
  have heinj : Set.InjOn e (Finset.range k : Set ℕ) := by
    intro i hi j hj h
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    have := hv' (2 * i) (2 * j) (by omega) (by omega) h
    omega
  let g := Function.invFunOn e (Finset.range k : Set ℕ)
  have hg : ∀ p ∈ (Finset.range k).image e, g p < k ∧ e (g p) = p := by
    intro p hp
    have hp' : p ∈ e '' (Finset.range k : Set ℕ) := by simpa using hp
    exact ⟨Finset.mem_range.mp (Finset.mem_coe.mp (Function.invFunOn_mem hp')), Function.invFunOn_eq hp'⟩
  refine ⟨(Finset.range k).image e, fun p => v (2 * g p + 1), ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn heinj, Finset.card_range]
  · intro x hx y hy h
    obtain ⟨hx1, hx2⟩ := hg x hx
    obtain ⟨hy1, hy2⟩ := hg y hy
    have := hv' _ _ (by omega) (by omega) h
    rw [← hx2, ← hy2, show g x = g y by omega]
  · rw [Finset.disjoint_left]
    intro p hp hp2
    obtain ⟨q, hq, hqp⟩ := Finset.mem_image.mp hp2
    obtain ⟨hp1, hp3⟩ := hg p hp
    obtain ⟨hq1, _⟩ := hg q hq
    have : 2 * g p = 2 * g q + 1 := hv' _ _ (by omega) (by omega) (hp3.trans hqp.symm)
    omega
  · intro p hp
    obtain ⟨hp1, hp2⟩ := hg p hp
    exact ⟨2 * g p, by omega, hp2, rfl⟩
