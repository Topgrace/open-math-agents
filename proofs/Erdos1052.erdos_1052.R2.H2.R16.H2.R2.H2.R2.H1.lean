import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R16_H2_R2_H2_R2

private theorem prime_count_core (d M : ℕ) (S : Finset ℕ) (hd : d.Prime) (hM : 0 < M)
    (hS : ∀ p ∈ S, p.Prime) (h : ∏ p ∈ S, (1 + p) ∣ M * ∏ p ∈ S, p) :
    (S.filter fun p => d ∣ p + 1).card ≤ M.factorization d + 1 := by
  have h1 : d ^ (S.filter fun p => d ∣ p + 1).card ∣ ∏ p ∈ S, (1 + p) := by
    rw [← Finset.prod_filter_mul_prod_filter_not S (fun p => d ∣ p + 1), ← Finset.prod_const]
    exact Dvd.dvd.mul_right (Finset.prod_dvd_prod_of_dvd _ _ fun q hq => by
      rw [add_comm]; exact (Finset.mem_filter.mp hq).2) _
  have hR : Nat.Coprime (d ^ (S.filter fun p => d ∣ p + 1).card) (∏ p ∈ S.erase d, p) :=
    Nat.Coprime.pow_left _ (Nat.Coprime.prod_right fun p hp =>
      (Nat.coprime_primes hd (hS p (Finset.mem_of_mem_erase hp))).mpr
        (Finset.ne_of_mem_erase hp).symm)
  have h2 : ∏ p ∈ S, p ∣ d * ∏ p ∈ S.erase d, p := by
    by_cases h3 : d ∈ S
    · rw [Finset.mul_prod_erase S (fun p => p) h3]
    · rw [Finset.erase_eq_of_notMem h3]; exact Dvd.intro_left d rfl
  have h4 : d ^ (S.filter fun p => d ∣ p + 1).card ∣ (M * d) * ∏ p ∈ S.erase d, p :=
    h1.trans (h.trans (by rw [mul_assoc]; exact Nat.mul_dvd_mul_left M h2))
  have h5 := hR.dvd_of_dvd_mul_right h4
  rw [hd.pow_dvd_iff_le_factorization (Nat.mul_ne_zero hM.ne' hd.ne_zero),
    Nat.factorization_mul hM.ne' hd.ne_zero, Finsupp.add_apply, hd.factorization_self] at h5
  exact h5

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R16_H2_R2_H2_R2.H1 := by
  intro P b c L hP h hL
  have hM : 0 < 2 ^ b * 3 ^ c := by positivity
  have h' : ∏ p ∈ P, (1 + p) ∣ 2 ^ b * 3 ^ c * ∏ p ∈ P, p := by
    rw [Finset.prod_congr rfl (fun p _ => add_comm 1 p)]; exact h
  have hinj : ∀ r ∈ P, ∀ q1 ∈ P, ∀ q2 ∈ P, r ∣ q1 + 1 → r ∣ q2 + 1 → q1 = q2 := by
    intro r hr q1 hq1 q2 hq2 h1 h2
    obtain ⟨hrp, hr2, hr3⟩ := hP r hr
    have hc := prime_count_core r _ P hrp hM (fun p hp => (hP p hp).1) h'
    have hf : (2 ^ b * 3 ^ c).factorization r = 0 := by
      rw [Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
        Nat.factorization_pow, Nat.factorization_pow, Finsupp.smul_apply, Finsupp.smul_apply,
        Nat.prime_two.factorization, Nat.prime_three.factorization, Finsupp.single_apply,
        Finsupp.single_apply, if_neg (Ne.symm hr2), if_neg (Ne.symm hr3)]
      simp
    rw [hf] at hc
    exact Finset.card_le_one.mp hc q1 (Finset.mem_filter.mpr ⟨hq1, h1⟩) q2
      (Finset.mem_filter.mpr ⟨hq2, h2⟩)
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℕ, ∀ q, ((∃ r ∈ P, r ∣ q + 1) → g q ∈ P ∧ g q ∣ q + 1) ∧
      ((¬ ∃ r ∈ P, r ∣ q + 1) → g q = q) := by
    classical
    refine ⟨fun q => if h : ∃ r ∈ P, r ∣ q + 1 then h.choose else q, fun q => ⟨fun h => ?_, fun h => ?_⟩⟩
    · dsimp only; rw [dif_pos h]; exact h.choose_spec
    · dsimp only; rw [dif_neg h]
  have gP : ∀ q ∈ P, g q ∈ P := by
    intro q hq
    by_cases hn : ∃ r ∈ P, r ∣ q + 1
    · exact ((hg q).1 hn).1
    · rw [(hg q).2 hn]; exact hq
  have iterP : ∀ i, ∀ q ∈ P, g^[i] q ∈ P := by
    intro i
    induction i with
    | zero => intro q hq; simpa using hq
    | succ i ih => intro q hq; rw [Function.iterate_succ_apply']; exact gP _ (ih q hq)
  have hmin : ∀ q, ∃ d, q ∈ P → d ≤ L ∧ (¬ ∃ r ∈ P, r ∣ g^[d] q + 1) ∧
      ∀ i < d, ∃ r ∈ P, r ∣ g^[i] q + 1 := by
    intro q
    by_cases hq : q ∈ P
    swap
    · exact ⟨0, fun h => absurd h hq⟩
    have hex : ∃ d, d ≤ L ∧ ¬ ∃ r ∈ P, r ∣ g^[d] q + 1 := by
      by_contra hcon
      have hall : ∀ d ≤ L, ∃ r ∈ P, r ∣ g^[d] q + 1 := fun d hd => by
        by_contra hn; exact hcon ⟨d, hd, hn⟩
      have := hL (L + 1) (fun i => g^[i] q) (fun i _ => iterP i q hq) (fun i hi => by
        simp only [Function.iterate_succ_apply']
        exact ((hg _).1 (hall i (by omega))).2)
      omega
    classical
    obtain ⟨hd1, hd2⟩ := Nat.find_spec hex
    refine ⟨Nat.find hex, fun _ => ⟨hd1, hd2, fun i hi => ?_⟩⟩
    have hmn := Nat.find_min hex hi
    by_contra hn
    exact hmn ⟨le_trans (Nat.le_of_lt hi) hd1, hn⟩
  choose D hD using hmin
  have key : ∀ d, ∀ q1 ∈ P, ∀ q2 ∈ P, (∀ i < d, ∃ r ∈ P, r ∣ g^[i] q1 + 1) →
      (∀ i < d, ∃ r ∈ P, r ∣ g^[i] q2 + 1) → g^[d] q1 = g^[d] q2 → q1 = q2 := by
    intro d
    induction d with
    | zero => intro q1 _ q2 _ _ _ he; simpa using he
    | succ d ih =>
      intro q1 hq1 q2 hq2 h1 h2 he
      have hn1 := h1 0 (by omega)
      have hn2 := h2 0 (by omega)
      simp only [Function.iterate_zero, id] at hn1 hn2
      have hg1 := (hg q1).1 hn1
      have hg2 := (hg q2).1 hn2
      have hgg : g q1 = g q2 := ih (g q1) hg1.1 (g q2) hg2.1
        (fun i hi => by have := h1 (i + 1) (by omega); rwa [Function.iterate_succ_apply] at this)
        (fun i hi => by have := h2 (i + 1) (by omega); rwa [Function.iterate_succ_apply] at this)
        (by rwa [Function.iterate_succ_apply, Function.iterate_succ_apply] at he)
      exact hinj (g q1) hg1.1 q1 hq1 q2 hq2 hg1.2 (hgg ▸ hg2.2)
  calc P.card ≤ ((P.filter fun q => ∀ r ∈ P, ¬ r ∣ q + 1) ×ˢ Finset.range (L + 1)).card := by
        apply Finset.card_le_card_of_injOn (fun q => (g^[D q] q, D q))
        · intro q hq
          have hq' : q ∈ P := by simpa using hq
          obtain ⟨hdL, hroot, _⟩ := hD q hq'
          simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_filter,
            Finset.mem_range]
          refine ⟨⟨iterP _ q hq', fun r hr hdiv => hroot ⟨r, hr, hdiv⟩⟩, by omega⟩
        · intro q1 hq1 q2 hq2 he
          have hq1' : q1 ∈ P := by simpa using hq1
          have hq2' : q2 ∈ P := by simpa using hq2
          simp only [Prod.mk.injEq] at he
          obtain ⟨he1, he2⟩ := he
          rw [he2] at he1
          exact key (D q2) q1 hq1' q2 hq2' (he2 ▸ (hD q1 hq1').2.2) (hD q2 hq2').2.2 he1
    _ = _ := by rw [Finset.card_product, Finset.card_range]
