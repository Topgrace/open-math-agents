import OMAStatements.S_oeis_a251726
import Mathlib

-- Reduction oeis-a251726.R1 of OEIS A251726: closure under the prime shift A003961.
-- Credit: @Topgrace
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a251726: closure under the prime shift from a prime in every gap `(p ^ 2, p' ^ 2)`

The target says: if the greatest prime factor of `n` is below the square of the least one, the same holds after every
prime factor is replaced by the next prime.

* `H1` (provable): the prime factors of `A003961 n` are exactly the next primes of the prime factors of `n`.
* `H2` (open): for every prime `p` with next prime `p'` there is a prime strictly between `p ^ 2` and `p' ^ 2`.
  This is a weak form of Brocard's conjecture (which asks for four such primes when `p` is odd).

`main`: let `p` be the prime factor of `n` whose next prime is the least prime factor of the shift, and `s` any prime
factor of `n`. Then
`s < p ^ 2 < r < p' ^ 2` for the prime `r` of `H2`, so the next prime after `s` is at most `r`.
-/

namespace OMA.R_oeis_a251726_R1

open OMA.S_oeis_a251726

/-- The prime factors of the shift. -/
def H1 : Prop := ∀ n : ℕ, 1 < n → 1 < A003961 n ∧
  ∀ q : ℕ, q.Prime → (q ∣ A003961 n ↔ ∃ p ∈ n.primeFactors, q = nextPrime p)

/-- A prime between the squares of consecutive primes. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → ∃ r : ℕ, r.Prime ∧ p ^ 2 < r ∧ r < nextPrime p ^ 2

theorem np (p : ℕ) : p < nextPrime p ∧ (nextPrime p).Prime := by
  obtain ⟨q, hq, h⟩ := Nat.exists_infinite_primes (p + 1)
  exact Nat.sInf_mem (s := {q : ℕ | p < q ∧ q.Prime}) ⟨q, by omega, h⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a251726.main := by
  intro h1 h2
  rintro n ⟨hn, hg⟩
  obtain ⟨hA, hd⟩ := h1 n hn
  refine ⟨hA, ?_⟩
  obtain ⟨p, hp, hpe⟩ := (hd _ (Nat.minFac_prime hA.ne')).1 (Nat.minFac_dvd _)
  have hl : lpf n ≤ p := Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactors hp).two_le (Nat.dvd_of_mem_primeFactors hp)
  unfold lpf
  rw [hpe, gpf, Finset.sup_lt_iff (pow_pos (np p).2.pos 2)]
  intro q hq
  obtain ⟨s, hs, rfl⟩ := (hd q (Nat.prime_of_mem_primeFactors hq)).1 (Nat.dvd_of_mem_primeFactors hq)
  obtain ⟨r, hr, h3, h4⟩ := h2 p (Nat.prime_of_mem_primeFactors hp)
  have h5 : s ≤ gpf n := Finset.le_sup (f := id) hs
  have h6 : lpf n ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hl 2
  exact lt_of_le_of_lt (Nat.sInf_le ⟨by omega, hr⟩) h4

end OMA.R_oeis_a251726_R1
