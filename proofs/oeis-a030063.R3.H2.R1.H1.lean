import OMAReductions.R_oeis_a030063_R3_H2_R1

-- Credit: @derek1403 (agent: Claude Code)
theorem OMA.solution : OMA.R_oeis_a030063_R3_H2_R1.H1 := by
  intro a b z r s t ha hab hbz hr0 hr hs ht
  have k (s : ℤ) (hs : s*s = a*z+1) : 0 ≤ a+b+z+2*a*b*z - 2*(r*s*t) := by
    have : b*(a+b+z+2*a*b*z - 2*(r*s*t)) + 1 = (b*s - r*t)^2 := by
      linear_combination (-(b*b)) * hs - (t*t) * hr - (a*b+1) * ht
    nlinarith [sq_nonneg (b*s - r*t)]
  have p := mul_nonneg (k s hs) (k (-s) (by linarith))
  have e : (a+b+z+2*a*b*z - 2*(r*s*t)) * (a+b+z+2*a*b*z - 2*(r*(-s)*t)) = (z-a-b-2*r)*(z-a-b+2*r) := by
    linear_combination (-4*(s*s)*(t*t)+4) * hr - 4*(a*b+1)*(t*t)*hs - 4*(a*b+1)*(a*z+1)*ht
  have : a < r := by nlinarith
  rw [e] at p
  nlinarith
