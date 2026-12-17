import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R3_H1_R1_H2_R2_H3_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R3_H1_R1_H2_R2_H3_R1.H1 := by
  intro N D B F r hr
  have key : ∀ l : List ℕ, l.Nodup → ∀ s : ℕ × ℕ, ∃ V : Finset ℕ,
      (∀ p ∈ V, p.Prime ∧ p ∉ F) ∧ (∀ p ∈ V, p ∈ l) ∧
      l.foldl (fun (s : ℕ × ℕ) p =>
        if p.Prime ∧ p ∉ F ∧ s.1.factorization p < s.2.factorization p then
          (s.1*p,s.2*(p+1)) else s) s = (s.1 * ∏ p ∈ V, p, s.2 * ∏ p ∈ V, (p+1)) := by
    intro l
    induction l with
    | nil => intro _ s; exact ⟨∅, by simp, by simp, by simp⟩
    | cons x l ih =>
      intro hnd s
      rw [List.nodup_cons] at hnd
      rw [List.foldl_cons]
      split_ifs with hc
      · obtain ⟨V, hV, hVl, hf⟩ := ih hnd.2 (s.1 * x, s.2 * (x + 1))
        have hxV : x ∉ V := fun h => hnd.1 (hVl x h)
        refine ⟨insert x V, fun p hp => ?_, fun p hp => ?_, ?_⟩
        · rcases Finset.mem_insert.mp hp with rfl | hp
          · exact ⟨hc.1, hc.2.1⟩
          · exact hV p hp
        · rcases Finset.mem_insert.mp hp with rfl | hp
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hVl p hp)
        · rw [hf, Finset.prod_insert hxV, Finset.prod_insert hxV, mul_assoc, mul_assoc]
      · obtain ⟨V, hV, hVl, hf⟩ := ih hnd.2 s
        exact ⟨V, hV, fun p hp => List.mem_cons_of_mem _ (hVl p hp), hf⟩
  obtain ⟨V, hV, -, hf⟩ := key _ (List.nodup_reverse.mpr (List.nodup_range)) (N, D)
  refine ⟨V, hV, ?_⟩
  have h' : r = (N * ∏ p ∈ V, p, D * ∏ p ∈ V, (p + 1)) := hf
  rw [h'] at hr
  exact hr
