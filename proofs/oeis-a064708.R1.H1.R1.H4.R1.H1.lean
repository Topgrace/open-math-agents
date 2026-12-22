import OMAReductions.R_oeis_a064708_R1_H1_R1_H4_R1

theorem OMA.solution : OMA.R_oeis_a064708_R1_H1_R1_H4_R1.H1 := by
  intro e x he hx
  constructor <;> intro h
  · obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le hx
    have k (n) (h : n ∣ 3 ^ e) (_ : n ≠ 1) : 3 ∣ n := by
      by_contra c
      have := (Nat.prime_three.coprime_iff_not_dvd.2 c).symm.pow_right e |>.eq_one_of_dvd h
      omega
    have f : 3 ^ e = (2 * z + 3) * (2 * z + 5) := by linarith
    have := k _ ⟨_, f⟩
    have := k _ (Dvd.intro_left _ f.symm)
    omega
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le he
    rcases x.even_or_odd' with ⟨y, rfl | rfl⟩ <;> ring_nf at h <;> omega
