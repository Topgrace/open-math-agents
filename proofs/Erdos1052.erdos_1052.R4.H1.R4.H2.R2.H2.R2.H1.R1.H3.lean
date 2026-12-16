import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H2_R2_H1_R1

private theorem chain_aux (P : ℕ → Prop) (A : ℕ)
    (hA : ∀ b k : ℕ, (∀ i < k, P (1 + 2 ^ i * b)) → k ≤ A) :
    ∀ (t : List ℕ) (x r : ℕ), (∀ p ∈ x :: t, 0 < p ∧ P p) →
      (∀ i ≤ r, P (1 + 2 ^ i * (x - 1))) →
      (x :: t).length + r ≤
        ((((x :: t).zip (x :: t).tail).filter (fun e => e.1 + 1 ≠ 2 * e.2)).length + 1) * A := by
  intro t
  induction t with
  | nil =>
    intro x r _ hr
    have := hA (x - 1) (r + 1) (fun i hi => hr i (by omega))
    simp; omega
  | cons y t ih =>
    intro x r hl hr
    have hy := hl y (by simp)
    have hl' : ∀ p ∈ y :: t, 0 < p ∧ P p := fun p hp => hl p (List.mem_cons_of_mem x hp)
    have hy0 : ∀ i ≤ 0, P (1 + 2 ^ i * (y - 1)) := by
      intro i hi
      obtain rfl : i = 0 := by omega
      simpa [show 1 + (y - 1) = y by omega] using hy.2
    by_cases hb : x + 1 = 2 * y
    · have hr' : ∀ i ≤ r + 1, P (1 + 2 ^ i * (y - 1)) := by
        intro i hi
        rcases i with _ | i
        · exact hy0 0 le_rfl
        · have := hr i (by omega)
          rwa [show 2 ^ (i + 1) * (y - 1) = 2 ^ i * (x - 1) by
            rw [pow_succ, mul_assoc]; congr 1; omega]
      have := ih y (r + 1) hl' hr'
      simp only [List.tail_cons, List.zip_cons_cons, List.filter_cons, List.length_cons] at this ⊢
      rw [if_neg (by simpa using hb)]
      omega
    · have h1 := hA (x - 1) (r + 1) (fun i hi => hr i (by omega))
      have := ih y 0 hl' hy0
      simp only [List.tail_cons, List.zip_cons_cons, List.filter_cons, List.length_cons] at this ⊢
      rw [if_pos (by simpa using hb), List.length_cons]
      nlinarith

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H2_R2_H1_R1.H3 := by
  intro P A hA l hl
  cases l with
  | nil => simp
  | cons x t =>
    have hx := hl x (by simp)
    have := chain_aux P A hA t x 0 hl (fun i hi => by
      obtain rfl : i = 0 := by omega
      simpa [show 1 + (x - 1) = x by omega] using hx.2)
    omega
