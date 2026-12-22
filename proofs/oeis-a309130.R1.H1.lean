import OMAReductions.R_oeis_a309130_R1
import Mathlib

-- Credit: @Topgrace

theorem OMA.solution : OMA.R_oeis_a309130_R1.H1 := by
  have key : ∀ q e : ℕ, 1 < q → q < 2 ^ 60 → 61 ≤ e → (2 : ZMod q) ^ e = 1 → ¬ (2 ^ e - 1).Prime := by
    intro q e h1 hq he h hp
    have hd : q ∣ 2 ^ e - 1 := (Nat.modEq_iff_dvd' Nat.one_le_two_pow).1
      ((ZMod.natCast_eq_natCast_iff _ _ _).1 (by push_cast; exact h.symm))
    have hN : 2 ^ 61 ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he
    generalize 2 ^ e = N at hd hp hN
    norm_num at hq hN
    rcases (Nat.dvd_prime hp).1 hd with h | h <;> omega
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact key 338193759479 _ (by norm_num) (by norm_num) (by norm_num) (by norm_num; reduce_mod_char)
  · exact key 231733529 _ (by norm_num) (by norm_num) (by norm_num) (by norm_num; reduce_mod_char)
  · exact key 62914441 _ (by norm_num) (by norm_num) (by norm_num) (by norm_num; reduce_mod_char)
  · exact key 295257526626031 _ (by norm_num) (by norm_num) (by norm_num) (by norm_num; reduce_mod_char)
