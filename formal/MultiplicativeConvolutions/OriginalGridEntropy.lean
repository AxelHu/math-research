import MultiplicativeConvolutions.ProductObservationEntropy
import MultiplicativeConvolutions.DependentStoppedCalendarLaw
import MultiplicativeConvolutions.BlockedSpareResampling
import MultiplicativeConvolutions.OriginalClockBlockEntropy

/-! The uncentered grid of the raw coded block vector really has the
sum of the individual original marginal grid entropies, with no common
alphabet, probability, or similarity on the different arms. -/
noncomputable section
namespace MultiplicativeConvolutions.OriginalGridEntropy
open MeasureTheory Set
open MultiplicativeConvolutions.CompactSubsystemCoding
open MultiplicativeConvolutions.DependentStoppedCalendarLaw
open MultiplicativeConvolutions.ActualAffineCalendarCoding
open MultiplicativeConvolutions.FiniteGridObservationEntropy
open MultiplicativeConvolutions.BlockedAffineCoding
open MultiplicativeConvolutions.BlockedSpareCoefficients
open MultiplicativeConvolutions.EncodedBlockLaw
open MultiplicativeConvolutions.GlobalAnalyticSublevel
open MultiplicativeConvolutions.ProductObservationEntropy
open MultiplicativeConvolutions.BernoulliPrefixLaw
open MultiplicativeConvolutions.OriginalClockBlockEntropy
open scoped Classical
variable {I : Type*} [Fintype I] {m : I→ℕ} [∀ i,NeZero (m i)] {E : I→Set ℝ}
  (C : ∀ i,CodingData (E i) (m i)) (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)]

def rawVec (w : Letters m) (i : I) := (C i).code (fun j=>w (i,j))

omit [Fintype I] [∀ i,NeZero (m i)] in
theorem rawVec_measurable : Measurable (rawVec C) :=
  measurable_pi_lambda _ fun i=>(C i).code_measurable.comp (measurable_pi_lambda _ fun j=>measurable_pi_apply (i,j))

omit [∀ i,NeZero (m i)] in
theorem rawVec_law :
    (Measure.infinitePi (fun p : I×ℕ=>μ p.1)).map (rawVec C)=Measure.pi (fun i=>rawLaw (C i) (μ i)) := by
  let G (w : Letters m) (i : I) (j : ℕ) := w (i,j)
  let F (x : ∀ i,ℕ→Fin (m i)) (i : I) := (C i).code (x i)
  have hG : Measurable G := measurable_pi_lambda _ fun i=>measurable_pi_lambda _ fun j=>measurable_pi_apply (i,j)
  have hF : Measurable F := measurable_pi_lambda _ fun i=>(C i).code_measurable.comp (measurable_pi_apply i)
  rw [show rawVec C=F ∘ G from rfl,←Measure.map_map hF hG,original_path_unflatten]
  letI (i : I) : IsProbabilityMeasure ((law (μ i)).map (C i).code) := inferInstanceAs (IsProbabilityMeasure (rawLaw (C i) (μ i)))
  exact Measure.pi_map_pi (fun i=>(C i).code_measurable.aemeasurable)

def scalarGrid (B : ℕ) (t x : ℝ) := clipCoordinate (radius B t) ⌊Real.exp t*x⌋
def marginalEntropy (ν : Measure ℝ) (B : ℕ) (t : ℝ) := obsEntropy ν (scalarGrid B t)

theorem true_product_grid {h : ℕ} (hh : 0<h) (B : ℕ) (t : ℝ) :
    let S := fun i=>blockedCoding (C i) hh
    let Q := Measure.infinitePi (fun p : I×ℕ=>encodedBlockMeasure h (μ p.1))
    obsEntropy Q (fun w=>floorWord (radius B t) (fun i=>Real.exp t*rawVec S w i))=
      ∑ i,marginalEntropy (rawLaw (C i) (μ i)) B t := by
  intro S Q
  let ρ (i : I) := encodedBlockMeasure h (μ i)
  letI (i:I) : IsProbabilityMeasure (ρ i) := inferInstanceAs (IsProbabilityMeasure (encodedBlockMeasure h (μ i)))
  have he : Q.map (rawVec S)=Measure.pi (fun i=>rawLaw (C i) (μ i)) := by
    have hh₀ := rawVec_law S ρ
    simpa only [S,ρ,blocked_rawLaw] using hh₀
  let f (x : I→ℝ) := fun i=>scalarGrid B t (x i)
  have hf₀ : Measurable (scalarGrid B t) := (measurable_of_countable (clipCoordinate _)).comp
    (Int.measurable_floor.comp (measurable_const.mul measurable_id))
  have hf : Measurable f := measurable_pi_lambda _ fun i=>hf₀.comp (measurable_pi_apply i)
  have h₁ : obsEntropy Q (f ∘ rawVec S)=obsEntropy (Q.map (rawVec S)) f := by
    unfold obsEntropy;congr 1;funext z;unfold obsWeight
    rw [Measure.map_apply (rawVec_measurable S) (hf (measurableSet_singleton _))];rfl
  change obsEntropy Q (f ∘ rawVec S)=_
  rw [h₁,he]
  exact obsEntropy_independent (fun i=>rawLaw (C i) (μ i)) (fun _=>scalarGrid B t) (fun _=>hf₀)
end MultiplicativeConvolutions.OriginalGridEntropy
