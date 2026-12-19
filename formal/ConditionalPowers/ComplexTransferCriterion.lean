import ConditionalPowers.PhysicalSimilarityCriterion
import ConditionalPowers.ComplexTransferBand
import Mathlib.Tactic
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal
namespace ConditionalPowers.ComplexTransferCriterion
open PhysicalSimilarityCriterion ComplexTransferBand
open TransferStops OrdinaryStop FirstGoodCylinders BernoulliPrepend BernoulliBands
  CylinderGain PhysicalBandDensity BandDeletion PrefixSimilarity
variable {I : Type*} [Fintype I] [DecidableEq I] {A : I→Type*}
  [∀ i,Fintype (A i)] [∀ i,MeasurableSpace (A i)] [∀ i,MeasurableSingletonClass (A i)]
  {T : I→Type*} [∀ i,MeasurableSpace (T i)]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

omit [∀ i,MeasurableSingletonClass (A i)] in
theorem of_complex (p : ∀ i,Measure (A i)) [∀ i,IsProbabilityMeasure (p i)] (S : ∀ i,A i→T i→T i)
    (code : ∀ i,(ℕ→A i)→T i) (v : Rect A) (f : (∀ i,T i)→V) (d : ∀ i,A i→ℝ)
    (pad : ∀ i,A i) {b : ℝ} (hb : 0<b) (hd : ∀ i a,b≤d i a) (φ : SchwartzMap V ℂ) (δ : ℝ)
    (H : TestWith p S code v f d pad hb hd (diff φ) δ) :
    Test p S code v f d pad hb hd (realPart φ) δ := by
  classical
  obtain ⟨c,C,U,hc,hu,hg⟩ := H
  refine ⟨c,C,U,hc,hu,?_⟩
  filter_upwards [hg] with j hj
  obtain ⟨u,hu,hj⟩ := hj
  refine ⟨u,hu,le_trans (Finset.sum_le_sum (fun w _=>?_)) hj⟩
  exact mul_le_mul_right (ComplexTransferBand.lower φ _ _) _

#print axioms of_complex
end ConditionalPowers.ComplexTransferCriterion
