import ConditionalPowers.OriginalSourceNull
import ConditionalPowers.OriginalAddressSpan
import ConditionalPowers.OriginalNullReadout
noncomputable section
open Set Metric Real MeasureTheory Function
open scoped ENNReal
namespace ConditionalPowers.OriginalSourceNull
open BernoulliPrepend TransferStops StoppedAffineProduct RealStopGeometry NormalizedWordOperator StoppedDoubleDeletion OriginalPulledCone
variable {I : Type*} [Fintype I] [DecidableEq I] {A : I → Type*}
    [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
    {T : I → Type*} [∀ i, NormedAddCommGroup (T i)] [∀ i, NormedSpace ℝ (T i)]
    [∀ i, FiniteDimensional ℝ (T i)] [∀ i, MeasurableSpace (T i)]
    [∀ i, BorelSpace (T i)] [∀ i, SecondCountableTopology (T i)]
/-- Genuine paper source: the ambient affine space of each factor is its own affine span. No product anti-concentration hypothesis is an input. -/
theorem fromSpans (p : ∀ i, Measure (A i)) [∀ i, IsProbabilityMeasure (p i)]
    (L : ∀ i, A i → T i →L[ℝ] T i) (b : ∀ i, A i → T i)
    (code : ∀ i, (ℕ → A i) → T i) (hm : ∀ i, Measurable (code i))
    (rec : ∀ i z, code i z = b i (z 0) + L i (z 0) (code i (fun j => z (j+1))))
    (d : ∀ i, A i → ℝ) {m B : ℝ} (hmin : 0 < m) (hd : ∀ i a, m ≤ d i a)
    (hB : 0 ≤ B) (hmax : ∀ i a, d i a ≤ B)
    (pad : ∀ i, A i) (hL : ∀ i a x, ‖L i a x‖ = exp (-d i a) * ‖x‖)
    {R : ℝ} (hr : ∀ x, ‖RealStopGeometry.eval code x‖ ≤ R)
    (hp:∀ i a,0<p i {a})
    (span:∀ i,affineSpan ℝ (Set.range (code i))=⊤):OriginalNullReadout.All ((addressLaw p).map (RealStopGeometry.eval code)):=by
  have full:=OriginalAddressSpan.rows code (fun i _=>pad i) span
  intro U ou conn f an nontriv
  exact ae p L b code hm rec d hmin hd hB hmax pad hL hr hp full ou conn an nontriv
#print axioms fromSpans
end ConditionalPowers.OriginalSourceNull
