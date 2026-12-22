import OMAStatements.S_oeis_a231119
import Mathlib

-- Reduction oeis-a231119.R1 of OEIS A231119: least k with n*k^k + 1 prime, or 0.
-- Credit: @Topgrace
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a231119: only multiples of 6 matter

The target says that `5 * k ^ k + 1` is composite for every `k ≥ 1`.

* `H1` (provable): `k` not a multiple of `6`. If `k` is odd the number is even and at least `6`. If `k` is even
  and prime to `3` then `k ^ k` is a square prime to `3`, so `5 * k ^ k + 1 ≡ 5 + 1 ≡ 0 (mod 3)`.
* `H2` (open): the multiples of `6`, where no fixed small prime divides every value.

`main` combines them and unfolds the `sInf`.
-/

namespace OMA.R_oeis_a231119_R1

/-- `k` is not a multiple of `6`. -/
def H1 : Prop := ∀ k : ℕ, 1 ≤ k → ¬ 6 ∣ k → ¬ (5 * k ^ k + 1).Prime

/-- `k = 6 * m`. -/
def H2 : Prop := ∀ m : ℕ, 1 ≤ m → ¬ (5 * (6 * m) ^ (6 * m) + 1).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a231119.main := by
  intro h1 h2
  unfold OMA.S_oeis_a231119.a
  rw [Nat.sInf_eq_zero]
  right
  ext k
  simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
  intro hk
  by_cases h : 6 ∣ k
  · obtain ⟨m, rfl⟩ := h
    exact h2 m (by omega)
  · exact h1 k hk h

end OMA.R_oeis_a231119_R1
