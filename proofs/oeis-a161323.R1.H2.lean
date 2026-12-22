import OMAReductions.R_oeis_a161323_R1

-- Credit: @manolosake
theorem OMA.solution : OMA.R_oeis_a161323_R1.H2 := by
  intro n hp hn
  have h (d) (hd : d ∈ n.divisors) : (d : ZMod 4) + (n / d : ℕ) = 0 ∧ (d : ZMod 4) ≠ (n / d : ℕ) := by
    have : ∀ a b : ZMod 4, a * b = 3 → a + b = 0 ∧ a ≠ b := by decide
    apply this
    rw [← Nat.cast_mul, Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd), ← ZMod.natCast_mod, hn]; rfl
  have s := Finset.sum_involution (s := n.divisors) (f := (Nat.cast : ℕ → ZMod 4)) (fun d _ => n / d) (fun d hd => (h d hd).1)
    (fun d hd _ e => (h d hd).2 (by rw [e])) (fun d hd => by simp_all [Nat.div_dvd_of_dvd]) (fun d hd => by simp_all [Nat.div_div_self])
  rw [← Nat.cast_sum, (Nat.perfect_iff_sum_divisors_eq_two_mul hp.2).1 hp, ZMod.natCast_eq_zero_iff] at s
  omega
