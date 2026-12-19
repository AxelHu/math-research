import ConditionalPowers.OriginalGPDarkLaw
import ConditionalPowers.OriginalGPRotations
import ConditionalPowers.OriginalSharpEndpoints
import Mathlib.Tactic
noncomputable section
open Set Function MeasureTheory
open scoped ENNReal
namespace ConditionalPowers.OriginalSharpPaper
open OriginalGPRotations OriginalSharpGP OriginalSharpIndices OriginalGPDarkLaw OriginalChartStrictness
open OriginalSharpModel OriginalMixedStarEdges OriginalSharpPlaneObstruction FibreMeasure
/-- Exactly the portion of the cited Section 2 rank-plus-cost projection input needed on the explicit 169-map source. No direction has been assigned dimension one. -/
structure ClockData (ι:Type*) where
  V:ι→Submodule ℝ ℂ
  cost:ι→ℝ
  whole:ι
  wholeSpace:V whole=⊤
  wholeCost:cost whole=0
  nonneg:∀ i,0≤cost i
  invariant:∀ i,wStable (V i)
  identity:∀ i,exponent≤Module.finrank ℝ (V i)+cost i
  label:Circle→ℝ
  exact_label:∀ v,exactLocal (sigma v) (label v)
  lower:∀ v i,label v≤rk (P v) (V i)+cost i
  attained:∀ v,∃ i,label v=rk (P v) (V i)+cost i
theorem line {ι:Type*} (h:ClockData ι):∀ v,exactLocal (sigma v) 1:=
  formula h.V h.cost h.whole h.wholeSpace h.wholeCost h.nonneg h.invariant source.1 h.identity
    h.label h.exact_label h.lower h.attained
/-- All real dimensions in one statement. The noninteger branch has no external dimension formula; only the integer construction uses Section 2 on a single fixed source. -/
theorem projection {ι:Type*} (h:ClockData ι) {m k:ℕ} {t:ℝ} (hk:0<k) (kt:(k:ℝ)<t) (tm:t≤m):Sharp m k t:=by
  by_cases e:t=(⌈t⌉₊:ℝ)
  · have out:Sharp m k (⌈t⌉₊:ℝ):=OriginalSharpEndpoints.integer hk (Nat.lt_ceil.mpr kt) (Nat.ceil_le.mpr tm) (line h)
    exact e.symm ▸ out
  · exact noninteger hk kt tm (lt_of_le_of_ne (Nat.le_ceil t) e)
/-- Every k-arm star fails at the endpoint for one compact analytic image of an explicit self-similar product. This is a statement for every choice of pins. -/
theorem star {ι:Type*} (h:ClockData ι) (a:ℕ):
    ∃ v:Circle,
    let K:=OriginalSharpStar.set a (N v)
    let ρ:=OriginalSharpStar.m a (sigma v)
    IsCompact K ∧ (∀ᵐ x ∂ρ,x∈K) ∧ exactLocal ρ (a+1:ℕ) ∧ dimH K=((a+1:ℕ):ℝ≥0∞) ∧ volume K=0 ∧
      ∀ (edge:Fin (a+1)→Edge (E (a+1))) (p:Fin (a+1)→E (a+1)),
      let f:=actual edge p ∘ (EuclideanSpace.equiv (Fin (a+1)) ℝ).symm
      volume (f '' K)=0 ∧ ¬ρ.map f≪volume:=OriginalSharpEndpoints.star a (line h)
#print axioms line
#print axioms projection
#print axioms star
end ConditionalPowers.OriginalSharpPaper
