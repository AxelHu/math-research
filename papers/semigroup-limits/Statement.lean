import SemigroupLimits

/-!
# Semigroup limits, checked endpoints

The finite ratio input is explicit. It is supplied in the paper by
the theorem on minimal unit equations. The final examples start from
a finite law and concern crossing probabilities and the expression
obtained by counting pairings.
-/

open SemigroupLimits

section

variable {n : ℕ} {R : Finset ℚ} {S : Set ℤ} {P : Wave}
  (hR : Ratios (4*n) S R) (h0 : 0 ∈ S) (hS : ∀ x ∈ S, -x ∈ S)
  (hP : Modes (Sumset n S) P)

include hR h0 hS hP

example : fourth P ≤ fourthConstant n R * (energy P)^2 :=
  hR.fourth_bound h0 hS hP

example {B : ℤ} (hB : 0 ≤ B) :
    ∃ W D : Wave, P = W + D ∧ Modes {k : ℤ | B < |k|} W ∧ Modes (Set.Icc (-B) B) D ∧
      (∀ f, GapDensity B f → 4 * ‖avg (P*f) - avg P‖^2 ≤ energy W) ∧
      (∀ z : ℂ, ∃ f, GapDensity B f ∧
        energy W ≤ 1024 * fourthConstant n R * ‖avg (P*f) - z‖^2) :=
  dual_estimate hR h0 hS hB hP

end

example {B : ℤ} {f : Wave} (h : GapDensity B f) :
    (∀ t : ℝ, AnalyticAt ℝ (fun u : ℝ => f (u : Point)) t) ∧
    (∀ x, ∃ y : ℝ, 1/2 ≤ y ∧ y ≤ 3/2 ∧ f x = y) ∧ avg f = 1 ∧
    (∀ n : ℤ, n ≠ 0 → |n| ≤ B → fourierCoeff f n = 0) :=
  ⟨h.analytic, h.bounds, h.normalized, h.gap⟩

section

variable {A : Type*} [Fintype A] (p : RowLaw A) (k : A → ℝ)

example (n : ℕ) (F : ℝ → ℝ) :
    p.draws k n F =
      ∑ x : Fin n → A, (∏ i, p.w (x i)) * F (∑ i, k (x i)) :=
  p.draws_sum k n F

example (a b n : ℕ) (B : ℝ) :
    p.crossing k a b B ≤ 2 * p.crossing k (a+n) (b+n) B :=
  p.crossing_smaller k a b n B

example (hk : ∀ i, 0 ≤ k i) (a b : ℕ) (M : ℝ) :
    p.crossing k a b ((a+b : ℕ)*M) ≤ (a+b : ℕ) * p.tail k M :=
  p.crossing_upper k hk a b M

example {q : ℕ} (hq : 0 < q) (M : ℝ) :
    p.tail k M ^ q ≤ p.crossing k q 0 (q*M) :=
  p.crossing_lower k hq M

example (a b : ℕ) (B x E : ℝ) (h : |x - p.pairMass k a b B| ≤ E) :
    (a.factorial : ℝ) * b.factorial * p.crossing k a b B - E ≤ x ∧
    x ≤ RowLaw.pairFactor a b * (2 * p.crossing k a b B) + E :=
  p.pairMass_with_error k a b B x E h

end

#print axioms SemigroupLimits.dual_estimate
#print axioms SemigroupLimits.Ratios.fourth_bound
#print axioms SemigroupLimits.RowLaw.pairMass_with_error
#print axioms SemigroupLimits.RowLaw.crossing_upper
#print axioms SemigroupLimits.RowLaw.crossing_lower
