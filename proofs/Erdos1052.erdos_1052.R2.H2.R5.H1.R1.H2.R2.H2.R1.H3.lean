import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R5_H1_R1_H2_R2_H2_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H1_R1_H2_R2_H2_R1.H3 := by
  intro x b p R hR h hp hpR q hq
  obtain ⟨hqp, hqb, hq2⟩ := hR q hq
  have hm : ¬ q ∣ 2 * b * (∏ r ∈ R.erase q, r) * p := by
    intro hd
    rcases hqp.dvd_mul.mp hd with hd | hd
    · rcases hqp.dvd_mul.mp hd with hd | hd
      · rcases hqp.dvd_mul.mp hd with hd | hd
        · exact hq2 ((Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).mp hd)
        · exact hqb hd
      · obtain ⟨r, hr, hqr⟩ := (Prime.dvd_finsetProd_iff hqp.prime _).mp hd
        have hrp : r.Prime := (hR r (Finset.mem_of_mem_erase hr)).1
        exact Finset.ne_of_mem_erase hr ((Nat.prime_dvd_prime_iff_eq hqp hrp).mp hqr).symm
    · exact hpR ((Nat.prime_dvd_prime_iff_eq hqp hp).mp hd ▸ hq)
  have hrhs : x * (1 + p) = q * (2 * b * (∏ r ∈ R.erase q, r) * p) := by
    rw [h, ← Finset.mul_prod_erase R (fun r => r) hq]; ring
  constructor
  · intro h1 h2
    have h3 : q * q ∣ x * (1 + p) := mul_dvd_mul h2 h1
    rw [hrhs] at h3
    exact hm (Nat.dvd_of_mul_dvd_mul_left hqp.pos h3)
  · intro h1
    have h3 : q ∣ x * (1 + p) := hrhs ▸ dvd_mul_right _ _
    exact (hqp.dvd_mul.mp h3).resolve_left h1
