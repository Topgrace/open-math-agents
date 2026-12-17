import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R3_H1_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R3_H1_R1.H3 := by
  classical
  intro P D huniq hchain
  let NL : ℕ → Prop := fun x => ∃ q ∈ P, q < x ∧ q ∣ x + 1
  have hc : ∀ x, ∃ y, (x ∈ P → NL x → y ∈ P ∧ y < x ∧ y ∣ x + 1) ∧ (¬ NL x → y = x) := by
    intro x
    by_cases h : NL x
    · obtain ⟨q, hq, h1, h2⟩ := h
      exact ⟨q, fun _ _ => ⟨hq, h1, h2⟩, fun hn => absurd ⟨q, hq, h1, h2⟩ hn⟩
    · exact ⟨x, fun _ h' => absurd h' h, fun _ => rfl⟩
  choose c hc1 hc2 using hc
  have hcP : ∀ x ∈ P, c x ∈ P := by
    intro x hx
    by_cases h : NL x
    · exact (hc1 x hx h).1
    · rw [hc2 x h]; exact hx
  have hiter : ∀ i x, x ∈ P → c^[i] x ∈ P := by
    intro i
    induction i with
    | zero => intro x hx; exact hx
    | succ i ih => intro x hx; rw [Function.iterate_succ_apply']; exact hcP _ (ih x hx)
  have hdepth : ∀ x, ∃ k, x ∈ P → ¬ NL (c^[k] x) := by
    intro x
    induction x using Nat.strong_induction_on with
    | _ x ih =>
      by_cases hx : x ∈ P
      · by_cases h : NL x
        · obtain ⟨hcx, hlt, _⟩ := hc1 x hx h
          obtain ⟨k, hk⟩ := ih (c x) hlt
          exact ⟨k + 1, fun _ => by rw [Function.iterate_succ_apply]; exact hk hcx⟩
        · exact ⟨0, fun _ => h⟩
      · exact ⟨0, fun h => absurd h hx⟩
  let d : ℕ → ℕ := fun x => Nat.find (hdepth x)
  have hd1 : ∀ x ∈ P, ¬ NL (c^[d x] x) := fun x hx => Nat.find_spec (hdepth x) hx
  have hd2 : ∀ x ∈ P, ∀ i < d x, NL (c^[i] x) := by
    intro x hx i hi
    have := Nat.find_min (hdepth x) hi
    by_contra h
    exact this (fun _ => h)
  have hinj : ∀ k x y, x ∈ P → y ∈ P → (∀ i < k, NL (c^[i] x)) → (∀ i < k, NL (c^[i] y)) →
      c^[k] x = c^[k] y → x = y := by
    intro k
    induction k with
    | zero => intro x y _ _ _ _ h; exact h
    | succ k ih =>
      intro x y hx hy hnx hny h
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at h
      have ha := hc1 _ (hiter k x hx) (hnx k (by omega))
      have hb := hc1 _ (hiter k y hy) (hny k (by omega))
      have hab : c^[k] x = c^[k] y :=
        huniq _ ha.1 _ (hiter k x hx) _ (hiter k y hy) ha.2.1 (h ▸ hb.2.1) ha.2.2 (h ▸ hb.2.2)
      exact ih x y hx hy (fun i hi => hnx i (by omega)) (fun i hi => hny i (by omega)) hab
  have hlen : ∀ x ∈ P, d x < D := by
    intro x hx
    have := hchain ((List.range (d x + 1)).map (fun i => c^[i] x)) ?_ ?_
    · simpa using this
    · intro p hp
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
      exact hiter i x hx
    · rw [List.isChain_map, List.isChain_iff_getElem]
      intro i hi
      simp only [List.length_range] at hi
      simp only [List.getElem_range]
      have := hc1 _ (hiter i x hx) (hd2 x hx i (by omega))
      rw [Function.iterate_succ_apply']
      exact ⟨this.2.1, this.2.2⟩
  have hcard : P.card ≤ ((P.filter (fun p => ∀ q ∈ P, q < p → ¬ q ∣ p+1)) ×ˢ Finset.range D).card := by
    apply Finset.card_le_card_of_injOn (fun x => (c^[d x] x, d x))
    · intro x hx
      have hx' : x ∈ P := hx
      simp only [Finset.coe_product, Set.mem_prod, Finset.coe_filter, Finset.coe_range,
        Set.mem_Iio]
      refine ⟨⟨hiter _ x hx', fun q hq hlt hdv => hd1 x hx' ⟨q, hq, hlt, hdv⟩⟩, hlen x hx'⟩
    · intro x hx y hy h
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      have hx' : x ∈ P := hx
      have hy' : y ∈ P := hy
      rw [h2] at h1
      exact hinj (d y) x y hx' hy' (h2 ▸ hd2 x hx') (hd2 y hy') h1
  rw [Finset.card_product, Finset.card_range] at hcard
  exact hcard
