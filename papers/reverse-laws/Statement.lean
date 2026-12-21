import ReverseLaws

/-!
# Finite jet witness in Lemma 2.2

For the test germ H = x + x^(k+2), the first 2k+2 Taylor coefficients
of H'P - Q(H) split into two bands. At degree j and j+k+1 the coefficients
are p_j - q_j and (k+2)p_j - j q_j, for 0 ≤ j ≤ k. Thus a zero jet forces
both vector fields to vanish. The passage to random analytic charts in
Lemma 2.2 is in the manuscript.
-/

open ReverseLaws

#print ReverseLaws.test
#print residual
#check band_coefficients
#check coefficient_witness
#check jet_witness
#check polynomial_witness
#print axioms ReverseLaws.jet_witness
