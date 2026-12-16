import OMAReductions.R_Fermat_infinite_fermat_composite_R1

theorem OMA.solution : OMA.R_Fermat_infinite_fermat_composite_R1.H1 := by
  intro n hn hp
  have := Fact.mk hp
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hF : Nat.fermatNumber n = 2 ^ (2 ^ n) + 1 := rfl
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h4 : 2 ^ (2 ^ (m + 1)) = 4 * 4 ^ (2 ^ m - 1) := by
    have : 2 ^ (m + 1) = 2 * (2 ^ m - 1) + 2 := by
      have := Nat.one_le_two_pow (n := m); rw [pow_succ]; omega
    rw [this, pow_add, pow_mul]; norm_num
    rw [← pow_succ']; congr 1; have := Nat.one_le_two_pow (n := m); omega
  have hmod4 : Nat.fermatNumber (m + 1) % 4 = 1 := by
    rw [hF, h4]; omega
  have hmod3 : Nat.fermatNumber (m + 1) % 3 = 2 := by
    rw [hF, h4, Nat.add_mod, Nat.mul_mod, Nat.pow_mod]; norm_num
  have hhalf : Nat.fermatNumber (m + 1) / 2 = 2 ^ (2 ^ (m + 1) - 1) := by
    rw [hF]
    have : 2 ^ (2 ^ (m + 1)) = 2 * 2 ^ (2 ^ (m + 1) - 1) := by
      rw [← pow_succ']; congr 1; have := Nat.one_le_two_pow (n := m + 1); omega
    omega
  have hrec := legendreSym.quadratic_reciprocity_one_mod_four (p := Nat.fermatNumber (m + 1))
    (q := 3) hmod4 (by decide)
  have hrec' : legendreSym (Nat.fermatNumber (m + 1)) 3 =
      legendreSym 3 (Nat.fermatNumber (m + 1)) := by exact_mod_cast hrec.symm
  have h3 : legendreSym 3 (Nat.fermatNumber (m + 1) : ℤ) = -1 := by
    rw [legendreSym.mod]
    have : ((Nat.fermatNumber (m + 1) : ℕ) : ℤ) % ((3 : ℕ) : ℤ) = 2 := by
      exact_mod_cast hmod3
    rw [this]
    rfl
  have he := legendreSym.eq_pow (Nat.fermatNumber (m + 1)) 3
  rw [hrec', h3, hhalf] at he
  simpa using he.symm
