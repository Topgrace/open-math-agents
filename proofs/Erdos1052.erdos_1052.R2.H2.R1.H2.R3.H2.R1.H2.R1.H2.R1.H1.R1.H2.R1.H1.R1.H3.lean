import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1

open scoped BigOperators

private theorem key3 (a p v : ℕ) (hp : p.Prime) (hd : p ∣ 2 ^ a + 1) (hv : 1 + p = 2 ^ v) :
    p = 3 := by
  have h2 := hp.two_le
  have hv2 : 1 ≤ v := by
    rcases v with _ | v
    · simp at hv; omega
    · omega
  have hmod : 2 ^ v ≡ 1 [MOD p] := by
    rw [← hv]; simp [Nat.ModEq]
  have hq : 2 ^ a + 1 ≡ 2 ^ (a % v) + 1 [MOD p] := by
    have e : 2 ^ a = (2 ^ v) ^ (a / v) * 2 ^ (a % v) := by
      rw [← pow_mul, ← pow_add, Nat.div_add_mod]
    rw [e]
    have h1 : (2 ^ v) ^ (a / v) ≡ 1 [MOD p] := by simpa using hmod.pow (a / v)
    exact Nat.ModEq.add_right 1 (by simpa using h1.mul_right (2 ^ (a % v)))
  have hd' : p ∣ 2 ^ (a % v) + 1 := (Nat.ModEq.dvd_iff hq dvd_rfl).mp hd
  have hle : p ≤ 2 ^ (a % v) + 1 := Nat.le_of_dvd (by positivity) hd'
  have hlt : a % v ≤ v - 1 := by have := Nat.mod_lt a (show 0 < v by omega); omega
  have hpow : 2 ^ (a % v) ≤ 2 ^ (v - 1) := Nat.pow_le_pow_right (by norm_num) hlt
  have hsplit : 2 ^ v = 2 * 2 ^ (v - 1) := by
    rw [← pow_succ']; congr 1; omega
  omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro a d c hd hc
  set F := c.primeFactors
  have hmul : ∀ (S : Finset ℕ) (f : ℕ → ℕ),
      ordCompl[2] (∏ x ∈ S, f x) = ∏ x ∈ S, ordCompl[2] (f x) := by
    intro S f
    induction S using Finset.induction_on with
    | empty => simp
    | insert x S hx ih => rw [Finset.prod_insert hx, Finset.prod_insert hx, Nat.ordCompl_mul, ih]
  have hO : ordCompl[2] ((1 + d) * ∏ p ∈ F, (1 + p)) =
      ordCompl[2] (1 + d) * ∏ p ∈ F, ordCompl[2] (1 + p) := by
    rw [Nat.ordCompl_mul, hmul]
  have h1d : 0 < ordCompl[2] (1 + d) := Nat.ordCompl_pos 2 (by omega)
  have hge3 : ∀ p ∈ F.erase 3, 3 ≤ ordCompl[2] (1 + p) := by
    intro p hp
    have hp3 := Finset.ne_of_mem_erase hp
    have hpF := Finset.mem_of_mem_erase hp
    have hpp := Nat.prime_of_mem_primeFactors hpF
    have hpd : p ∣ 2 ^ a + 1 := (Nat.dvd_of_mem_primeFactors hpF).trans hc
    have hpos := Nat.ordCompl_pos 2 (show 1 + p ≠ 0 by omega)
    have hodd := Nat.not_dvd_ordCompl Nat.prime_two (show 1 + p ≠ 0 by omega)
    have hne1 : ordCompl[2] (1 + p) ≠ 1 := by
      intro h1
      have h := Nat.ordProj_mul_ordCompl_eq_self (1 + p) 2
      rw [h1, mul_one] at h
      exact hp3 (key3 a p _ hpp hpd h.symm)
    omega
  have hpos : ∀ p ∈ F, 0 < ordCompl[2] (1 + p) := fun p _ => Nat.ordCompl_pos 2 (by omega)
  have hprod : 3 ^ (F.erase 3).card ≤ ∏ p ∈ F, ordCompl[2] (1 + p) := by
    calc 3 ^ (F.erase 3).card = ∏ p ∈ F.erase 3, 3 := by rw [Finset.prod_const]
      _ ≤ ∏ p ∈ F.erase 3, ordCompl[2] (1 + p) :=
          Finset.prod_le_prod (fun _ _ => Nat.zero_le _) hge3
      _ ≤ ∏ p ∈ F, ordCompl[2] (1 + p) :=
          Nat.le_of_dvd (Finset.prod_pos hpos)
            (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset 3 F))
  have hcard := Finset.pred_card_le_card_erase (s := F) (a := 3)
  have hlt : (F.erase 3).card < 3 ^ (F.erase 3).card := Nat.lt_pow_self (by norm_num)
  rw [hO]
  have : ∏ p ∈ F, ordCompl[2] (1 + p) ≤ ordCompl[2] (1 + d) * ∏ p ∈ F, ordCompl[2] (1 + p) :=
    Nat.le_mul_of_pos_left _ h1d
  omega
