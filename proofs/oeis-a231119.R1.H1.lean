import OMAReductions.R_oeis_a231119_R1
import Mathlib

-- Credit: @Topgrace

theorem OMA.solution : OMA.R_oeis_a231119_R1.H1 := by
  intro k hk h6 hp
  have h1 : 1 ≤ k ^ k := Nat.one_le_pow _ _ hk
  by_cases h2 : k % 2 = 1
  · have : k ^ k % 2 = 1 := by rw [Nat.pow_mod, h2]; simp
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 (by omega)
    omega
  · obtain ⟨m, hm⟩ : ∃ m, k = 2 * m := ⟨k / 2, by omega⟩
    have : k ^ k % 3 = 1 := by
      have h3 : k ^ 2 % 3 = 1 := by
        have : k % 3 = 1 ∨ k % 3 = 2 := by omega
        rcases this with h | h <;> simp [Nat.pow_mod, h]
      conv_lhs => rw [show k ^ k = (k ^ 2) ^ m by rw [← pow_mul, ← hm], Nat.pow_mod, h3]
      simp
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 (by omega)
    omega
