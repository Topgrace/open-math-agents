import OMAReductions.R_oeis_a251726_R1
import Mathlib

-- Credit: @Topgrace

open OMA.S_oeis_a251726

theorem np (p : ℕ) : p < nextPrime p ∧ (nextPrime p).Prime := by
  obtain ⟨q, hq, h⟩ := Nat.exists_infinite_primes (p + 1)
  exact Nat.sInf_mem (s := {q : ℕ | p < q ∧ q.Prime}) ⟨q, by omega, h⟩

theorem OMA.solution : OMA.R_oeis_a251726_R1.H1 := by
  intro n hn
  have key : ∀ q, q.Prime → (q ∣ A003961 n ↔ ∃ p ∈ n.primeFactors, q = nextPrime p) := by
    intro q hq
    unfold A003961 Finsupp.prod
    rw [hq.prime.dvd_finsetProd_iff, Nat.support_factorization]
    refine exists_congr fun p => and_congr_right fun hp => ?_
    have h0 : n.factorization p ≠ 0 := by
      rw [← Finsupp.mem_support_iff, Nat.support_factorization]; exact hp
    exact ⟨fun h => (Nat.prime_dvd_prime_iff_eq hq (np p).2).1 (hq.dvd_of_dvd_pow h), fun h => h ▸ dvd_pow_self _ h0⟩
  refine ⟨?_, key⟩
  have hm : n.minFac ∈ n.primeFactors := Nat.mem_primeFactors.2 ⟨Nat.minFac_prime hn.ne', Nat.minFac_dvd n, by omega⟩
  have h7 := (key _ (np n.minFac).2).2 ⟨_, hm, rfl⟩
  have hpos : 0 < A003961 n := by
    unfold A003961 Finsupp.prod
    exact Finset.prod_pos fun p _ => pow_pos (np p).2.pos _
  exact lt_of_lt_of_le (np n.minFac).2.one_lt (Nat.le_of_dvd hpos h7)
