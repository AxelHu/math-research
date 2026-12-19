import ConditionalPowers.PhysicalBandDensity
import Mathlib.Tactic
noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal
namespace ConditionalPowers.OriginalLengthStarNormalize
open PhysicalBandDensity
variable {V:Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
/-- Normalizing the open source restriction multiplies the actual mass of every first-good cylinder by the same factor. It does not merely create unrelated Lp representatives. -/
theorem regular (μ:Measure V) (c:ℝ≥0) (h:Regular μ):Regular (c • μ):=by
  obtain ⟨g,law,integ,⟨ε,he,lp⟩,C,β,hC,hβ,shift⟩:=h
  refine ⟨fun y=>(c:ℝ)*g y,?_,integ.const_mul _,⟨ε,he,lp.const_mul _⟩,((c:ℝ)+1)*C,β,by positivity,hβ,?_⟩
  · change (c:ℝ≥0∞) • μ=_
    rw [law,←withDensity_smul' _ _ ENNReal.coe_ne_top];congr 1;funext y
    change (c:ℝ≥0∞)*ENNReal.ofReal (g y)=ENNReal.ofReal ((c:ℝ)*g y)
    rw [ENNReal.ofReal_mul (show 0≤(c:ℝ) from c.property)];simp
  · intro h
    have eq (y:V):‖(c:ℝ)*g (y+h)-(c:ℝ)*g y‖=(c:ℝ)*‖g (y+h)-g y‖:=by rw [←mul_sub,norm_mul,Real.norm_of_nonneg (show 0≤(c:ℝ) from c.property)]
    simp_rw [eq];rw [integral_const_mul]
    calc
      _≤(c:ℝ)*(C*‖h‖^β):=mul_le_mul_of_nonneg_left (shift h) c.property
      _≤((c:ℝ)+1)*C*‖h‖^β:=by nlinarith [mul_nonneg hC.le (Real.rpow_nonneg (norm_nonneg h) β)]
#print axioms regular
end ConditionalPowers.OriginalLengthStarNormalize
