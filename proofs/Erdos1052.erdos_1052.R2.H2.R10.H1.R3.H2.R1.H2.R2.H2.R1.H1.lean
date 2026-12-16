import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R3_H2_R1_H2_R2_H2_R1

private theorem bern_aux (a N : ℕ) (ha : 0 < a) :
    (1 + 1 / (a : ℚ)) ^ N ≤ 1 + (2 ^ N - 1) / a := by
  induction N with
  | zero => simp
  | succ N ih =>
    have ha' : (1 : ℚ) ≤ a := by exact_mod_cast ha
    have h2 : (1 : ℚ) ≤ 2 ^ N := one_le_pow₀ (by norm_num)
    have hc : (0 : ℚ) ≤ (2 ^ N - 1) / a := div_nonneg (by linarith) (by positivity)
    rw [pow_succ]
    calc (1 + 1 / (a : ℚ)) ^ N * (1 + 1 / a) ≤ (1 + (2 ^ N - 1) / a) * (1 + 1 / a) := by
          gcongr
      _ = 1 + (2 ^ N - 1) / a + 1 / a + (2 ^ N - 1) / a / a := by ring
      _ ≤ 1 + (2 ^ N - 1) / a + 1 / a + (2 ^ N - 1) / a := by
          have := div_le_self hc ha'; linarith
      _ = 1 + (2 ^ (N + 1) - 1) / a := by ring

private theorem one_le_prod_aux (M : Multiset ℕ) :
    1 ≤ (M.map (fun a : ℕ => 1 + 1 / (a : ℚ))).prod := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons b M ih =>
    rw [Multiset.map_cons, Multiset.prod_cons]
    have h0 : (0 : ℚ) ≤ 1 / b := by positivity
    exact one_le_mul_of_one_le_of_one_le (by linarith) ih

private theorem prod_le_aux (a0 : ℕ) (ha0 : 0 < a0) (M : Multiset ℕ) (h : ∀ b ∈ M, a0 ≤ b) :
    (M.map (fun a : ℕ => 1 + 1 / (a : ℚ))).prod ≤ (1 + 1 / (a0 : ℚ)) ^ Multiset.card M := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons b M ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ, mul_comm _ (1 + 1 / (a0 : ℚ))]
    have hb : a0 ≤ b := h b (Multiset.mem_cons_self b M)
    have hb' : (1 : ℚ) + 1 / b ≤ 1 + 1 / a0 := by
      have : (0 : ℚ) < a0 := by exact_mod_cast ha0
      have : (a0 : ℚ) ≤ b := by exact_mod_cast hb
      gcongr
    exact mul_le_mul hb' (ih fun c hc => h c (Multiset.mem_cons_of_mem hc))
      (le_trans zero_le_one (one_le_prod_aux M)) (by positivity)

private theorem bound_mult : ∀ n : ℕ, ∀ r : ℚ, ∃ B : ℕ, ∀ M : Multiset ℕ,
    Multiset.card M ≤ n → (∀ a ∈ M, 0 < a) →
    (M.map (fun a : ℕ => 1 + 1 / (a : ℚ))).prod = r → ∀ a ∈ M, a ≤ B := by
  intro n
  induction n with
  | zero =>
    intro r
    refine ⟨0, fun M hM _ _ a ha => ?_⟩
    have : M = 0 := Multiset.card_eq_zero.mp (by omega)
    simp [this] at ha
  | succ n ih =>
    intro r
    choose Bf hBf using ih
    refine ⟨⌈(2 ^ (n + 1) - 1 : ℚ) / (r - 1)⌉₊ +
      ∑ a0 ∈ Finset.range (⌈(2 ^ (n + 1) - 1 : ℚ) / (r - 1)⌉₊ + 1), Bf (r / (1 + 1 / (a0 : ℚ))), ?_⟩
    intro M hM hpos hprod a ha
    have hne : M.toFinset.Nonempty := ⟨a, Multiset.mem_toFinset.mpr ha⟩
    obtain ⟨a0, ha0, hmin⟩ := M.toFinset.exists_min_image id hne
    rw [Multiset.mem_toFinset] at ha0
    have hmin' : ∀ b ∈ M, a0 ≤ b := fun b hb => hmin b (Multiset.mem_toFinset.mpr hb)
    have ha0pos := hpos a0 ha0
    have hsplit := Multiset.prod_map_erase (f := fun a : ℕ => 1 + 1 / (a : ℚ)) ha0
    have hg1 : (1 : ℚ) < 1 + 1 / (a0 : ℚ) := by
      have h00 : (0 : ℚ) < a0 := by exact_mod_cast ha0pos
      have : (0 : ℚ) < 1 / a0 := by positivity
      linarith
    have hr' := one_le_prod_aux (M.erase a0)
    have hr1 : 1 < r := by
      rw [← hprod, ← hsplit]
      nlinarith
    have hle : r ≤ 1 + (2 ^ (n + 1) - 1) / a0 := by
      calc r = (M.map (fun a : ℕ => 1 + 1 / (a : ℚ))).prod := hprod.symm
        _ ≤ (1 + 1 / (a0 : ℚ)) ^ Multiset.card M := prod_le_aux a0 ha0pos M hmin'
        _ ≤ (1 + 1 / (a0 : ℚ)) ^ (n + 1) := pow_le_pow_right₀ hg1.le hM
        _ ≤ _ := bern_aux a0 (n + 1) ha0pos
    have hA : a0 ≤ ⌈(2 ^ (n + 1) - 1 : ℚ) / (r - 1)⌉₊ := by
      have ha0q : (0 : ℚ) < a0 := by exact_mod_cast ha0pos
      have h1 : (a0 : ℚ) ≤ (2 ^ (n + 1) - 1 : ℚ) / (r - 1) := by
        rw [le_div_iff₀ (by linarith)]
        have h2 : r - 1 ≤ (2 ^ (n + 1) - 1) / (a0 : ℚ) := by linarith
        have h3 := mul_le_mul_of_nonneg_left h2 ha0q.le
        rw [mul_div_cancel₀ _ ha0q.ne'] at h3
        linarith
      exact_mod_cast h1.trans (Nat.le_ceil _)
    by_cases hae : a = a0
    · subst hae; omega
    · have ha' : a ∈ M.erase a0 := (Multiset.mem_erase_of_ne hae).mpr ha
      have hcard : Multiset.card (M.erase a0) ≤ n := by
        rw [Multiset.card_erase_of_mem ha0, Nat.pred_eq_sub_one]; omega
      have hprod' : ((M.erase a0).map (fun a : ℕ => 1 + 1 / (a : ℚ))).prod = r / (1 + 1 / (a0 : ℚ)) := by
        rw [eq_div_iff (by linarith), mul_comm, hsplit, hprod]
      have hb := hBf _ (M.erase a0) hcard (fun b hb => hpos b (Multiset.mem_of_mem_erase hb)) hprod' a ha'
      have hs : Bf (r / (1 + 1 / (a0 : ℚ))) ≤
          ∑ a0 ∈ Finset.range (⌈(2 ^ (n + 1) - 1 : ℚ) / (r - 1)⌉₊ + 1), Bf (r / (1 + 1 / (a0 : ℚ))) :=
        Finset.single_le_sum (f := fun a0 : ℕ => Bf (r / (1 + 1 / (a0 : ℚ)))) (fun _ _ => Nat.zero_le _)
          (Finset.mem_range.mpr (by omega))
      omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R3_H2_R1_H2_R2_H2_R1.H1 := by
  intro a b m ha hb
  obtain ⟨B, hB⟩ := bound_mult (m + 1) ((b : ℚ) / a)
  refine ⟨B, fun P hP hpos n h => ?_⟩
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · rw [h0, zero_mul, zero_mul] at h
      exact absurd h (Nat.mul_pos (Nat.mul_pos (by omega) ha)
        (Finset.prod_pos fun p _ => by omega)).ne'
    · exact h0
  have hQ : ((n ::ₘ P.val).map (fun x : ℕ => 1 + 1 / (x : ℚ))).prod = (b : ℚ) / a := by
    rw [Multiset.map_cons, Multiset.prod_cons]
    have hP' : (P.val.map (fun x : ℕ => 1 + 1 / (x : ℚ))).prod = ∏ p ∈ P, (1 + 1 / (p : ℚ)) := rfl
    rw [hP']
    have hc := congrArg (Nat.cast : ℕ → ℚ) h
    push_cast at hc
    have hxq : ∀ p ∈ P, (1 + 1 / (p : ℚ)) = (p + 1) / p := by
      intro p hp
      have : (p : ℚ) ≠ 0 := by exact_mod_cast (hpos p hp).ne'
      field_simp
    rw [Finset.prod_congr rfl hxq, Finset.prod_div_distrib]
    have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
    have haq : (a : ℚ) ≠ 0 := by exact_mod_cast ha.ne'
    have hpq : (∏ p ∈ P, (p : ℚ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun p hp => by exact_mod_cast (hpos p hp).ne'
    field_simp
    linear_combination hc
  refine hB _ (by rw [Multiset.card_cons]; exact Nat.succ_le_succ hP) (fun x hx => ?_) hQ n
    (Multiset.mem_cons_self n _)
  rcases Multiset.mem_cons.mp hx with rfl | hx
  · exact hn
  · exact hpos x hx
