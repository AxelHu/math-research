import TruncatedEntropy

/-! The upper estimate in Section 2 of preprint 216, for finitely many labels.
The first statement expands the row and price conditions for the explicit
profile. The second takes the exponential-race inequality as an input.
-/

namespace TruncatedEntropyStatements

open TruncatedEntropy Real MeasureTheory Finset

variable {ι : Type*} [Fintype ι] {q : ℝ} {w : ι → ℝ} {D : ι → Finset ℝ} {m : ℕ}

example (hq : 1 < q) (hw : ∀ i, 0 < w i) (hw1 : ∑ i, w i = 1)
    (hD : ∀ i, (D i).card ≤ m) :
    let u := 1 / q
    let p := 1 / (1 - u)
    let f := forecast u w D m
    (∀ i, Measurable (f i)) ∧
    (∃ R : ℝ, ∀ i v, 0 ≤ f i v ∧ f i v ≤ R) ∧
    (∀ (S : Finset ι) (a : ι → ℝ), (∀ i ∈ S, a i ∈ D i) →
      0 < ∑ i ∈ S, w i * exp (a i) →
      let z := log (∑ i ∈ S, w i * exp (a i))
      1 ≤ ∑ i ∈ S, w i * exp (a i - z) * (∫ x, f i (z - a i - x) ∂shiftLaw u)) ∧
    (∀ i, Integrable (fun v : ℝ => exp (-(w i * exp (-v))) * f i v ^ p)) ∧
    (∑ i, w i * ∫ v : ℝ, exp (-(w i * exp (-v))) * f i v ^ p) ≤
      (∑ i, w i * (-log (w i))) +
        log (1 + ∑ i, w i * min (-log (w i)) ((m : ℝ) ^ 2)) +
        constant p u (edgeFactor u) (recoveryFactor u) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hu : 0 < 1 / q := one_div_pos.mpr hq0
  have hu1 : 1 / q < 1 := (div_lt_iff₀ hq0).mpr (by linarith)
  have hp : 1 ≤ 1 / (1 - 1 / q) := (le_div_iff₀ (sub_pos.mpr hu1)).mpr (by linarith)
  obtain ⟨⟨hmeas, hbound, hrow⟩, hfin, hprice⟩ := upper_certificate hp hu hu1.le hw hw1 hD
  exact ⟨hmeas, hbound, hrow, hfin, hprice⟩

example (hq : 1 < q) (hw : ∀ i, 0 < w i) (hw1 : ∑ i, w i = 1)
    (hD : ∀ i, (D i).card ≤ m) {J d : ℝ} (hJ : 0 ≤ J) (hd : 0 < d)
    (race : ∀ f : ι → ℝ → ℝ, Covers (1 / q) w D f →
      FinitePrice (1 / (1 - 1 / q)) w f →
      Real.Gamma (1 / q) * J ≤ d * (price (1 / (1 - 1 / q)) w f) ^ (1 - 1 / q)) :
    let u := 1 / q
    let p := 1 / (1 - u)
    Real.Gamma u ^ p * (J / d) ^ p ≤
      entropy w + log (1 + truncated w m) + constant p u (edgeFactor u) (recoveryFactor u) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hu : 0 < 1 / q := one_div_pos.mpr hq0
  have hu1 : 1 / q < 1 := (div_lt_iff₀ hq0).mpr (by linarith)
  exact upper_from_race hu hu1 hw hw1 hD hJ hd race

end TruncatedEntropyStatements

/-! Lower estimates in Sections 3–5 and passage to increasing prefixes.
The last finite comparison uses the mixture and assignment bounds of
the model as hypotheses. -/

open TruncatedEntropy.Lower

#check common_alphabet
#check encode_pair
#check budget_compare
#check tangent
#check conditional_row
#check leader_payment
#check finite_lower
#check prefix_limits

#print axioms TruncatedEntropy.upper_certificate
#print axioms TruncatedEntropy.upper_from_race
#print axioms common_alphabet
#print axioms encode_pair
#print axioms conditional_row
#print axioms leader_payment
#print axioms finite_lower
#print axioms prefix_limits
