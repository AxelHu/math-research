import RareGates

/-! Lemma 10.2 and the rational gcd reduction in Theorem 10.1. -/

open Polynomial

#check RareGates.gate_energy_gt
#check RareGates.power_envelope
#check RareGates.no_inside_gate
#check RareGates.common_root_norm_ge
#check RareGates.complex_factor_dvd
#check RareGates.monic_factor_dvd
#check RareGates.gate_gcd_dvd

example {z : ℂ} {a b : ℝ} (h0 : 0 < ‖z‖) (h1 : ‖z‖ < 1)
    (ha : 3/4 < a) (ha' : a < 1) (hb : 1/3 < b) (hb' : b < 1)
    (hA : ‖1 + (z - z⁻¹)/2‖ = ‖z‖ ^ a)
    (hB : ‖1 + (z - z⁻¹) * (1 - z⁻¹)/4‖ = ‖z‖ ^ b) : False :=
  RareGates.no_inside_gate h0 h1 ha ha' hb hb' hA hB

example {h i j : ℕ} (lai : 3*h < 4*i) (hi : i < h) (lbj : h < 3*j) (hj : j < h) :
    gcd ((X : ℚ[X])^(2*h) + 2*X^h - 1 - 2*X^(h+i))
        (X^(3*h) + 3*X^(2*h) - X^h + 1 - 4*X^(2*h+j)) ∣ X^(2*h) - 1 :=
  RareGates.gate_gcd_dvd lai hi lbj hj
