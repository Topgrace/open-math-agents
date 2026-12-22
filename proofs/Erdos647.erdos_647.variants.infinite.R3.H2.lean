import OMAReductions.R_Erdos647_erdos_647_variants_infinite_R3

theorem OMA.solution : OMA.R_Erdos647_erdos_647_variants_infinite_R3.H2 := by
  intro j p hj hp
  have h : j.divisors ⊆ insert j (.Icc 1 (j / 2)) := fun d hd => by
    obtain ⟨⟨_ | _ | q, rfl⟩, -⟩ := Nat.mem_divisors.1 hd
    · omega
    · simp
    · have := Nat.pos_of_mul_pos_right hj
      simp only [Finset.mem_insert, Finset.mem_Icc]
      exact .inr ⟨this, (Nat.le_div_iff_mul_le two_pos).2 (by gcongr; omega)⟩
  rw [Nat.divisors_mul, hp.divisors]
  have := Finset.card_mul_le.trans (Nat.mul_le_mul ((Finset.card_le_card h).trans (Finset.card_insert_le ..)) (Finset.card_le_two (a := 1) (b := p)))
  simp at this; omega
