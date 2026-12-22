import OMAStatements.S_oeis_a309130

-- Reduction oeis-a309130.R1 of A309130: smallest prime factor of 2^(2^prime(n)-1) - 1.
-- Credit: @Topgrace
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a309130: remove every exponent below 61, and every exponent that is not a Mersenne exponent

Write `M p = 2 ^ p - 1`. The target says that `M (M p)` is composite for every prime `p ≥ 11`.

* `H1` (provable): the four Mersenne exponents `13, 17, 19, 31`. The known prime factors are
  `338193759479 ∣ M (M 13)`, `231733529 ∣ M (M 17)`, `62914441 ∣ M (M 19)` and
  `295257526626031 ∣ M (M 31)`; each is a modular power computation.
* `H2` (open): primes `p ≥ 61` for which `M p` is itself prime. No factor of `M (M 61)` is known.

`main` turns the index `n` into the prime `p`, and removes every `p` for which `M p` is composite,
because `M d ∣ M m` whenever `d ∣ m`.
-/

namespace OMA.R_oeis_a309130_R1

/-- The four Mersenne exponents between `11` and `60`. -/
def H1 : Prop := ∀ p ∈ ({13, 17, 19, 31} : Finset ℕ), ¬ (2 ^ (2 ^ p - 1) - 1).Prime

/-- Mersenne exponents from `61` on. -/
def H2 : Prop :=
  ∀ p : ℕ, 61 ≤ p → p.Prime → (2 ^ p - 1).Prime → ¬ (2 ^ (2 ^ p - 1) - 1).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a309130.main := by
  intro h1 h2 n hn
  unfold OMA.S_oeis_a309130.A077586
  have hp : (Nat.nth Nat.Prime (n - 1)).Prime := Nat.prime_nth_prime _
  have h11 : 11 ≤ Nat.nth Nat.Prime (n - 1) := by
    have h : Nat.nth Nat.Prime 4 = 11 := Nat.nth_count (p := Nat.Prime) (n := 11) (by norm_num)
    rw [← h]
    exact Nat.nth_monotone Nat.infinite_setOf_prime (by omega)
  generalize Nat.nth Nat.Prime (n - 1) = p at hp h11
  intro hM
  have hq : (2 ^ p - 1).Prime := Nat.Prime.of_mersenne hM
  by_cases h61 : 61 ≤ p
  · exact h2 p h61 hp hq hM
  · have : p ∈ ({13, 17, 19, 31} : Finset ℕ) := by
      push Not at h61
      interval_cases p <;> first | decide | (exfalso; revert hp; norm_num; done) |
        (exfalso; revert hq; norm_num; done)
    exact h1 p this hM

end OMA.R_oeis_a309130_R1
