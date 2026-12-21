import MovingLinks.FrameStrict
import MovingLinks.SimilarityData

/-! Test strictness at a single matrix, then pass to the full
compact family of normalized stopped-word operators. -/
noncomputable section
namespace MovingLinks.Similarities
open MeasureTheory SimilarityDimension DiagonalDimension ResonantClocks.Sublevel
open Function Set Module ConditionalPowers MovingExceptions.Strips
open ConditionalPowers.NormalizedWordOperator

variable {I : Type*} [Fintype I] {A Y : I → Type*}
    [∀ i, Fintype (A i)] [∀ i, NormedAddCommGroup (Y i)]
    [∀ i, InnerProductSpace ℝ (Y i)] [∀ i, FiniteDimensional ℝ (Y i)]
    (D : ∀ i, SIFS (A i) (Y i))
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    (e : (∀ i, Y i) ≃L[ℝ] X) (pad : ∀ i, A i)

def rawFrames : Set ((∀ i, Y i) →L[ℝ] (∀ i, Y i)) :=
  closure (frames (fun i => linear (D i)) (fun i => (D i).step) pad)

def family : Set (X →L[ℝ] X) := transport e '' rawFrames D pad

omit [FiniteDimensional ℝ X] in
theorem compact : IsCompact (family D e pad) := compact_transport e
  (NormalizedWordOperator.compact _ _ _ (fun i => length (D i)))

theorem invertible (G) (hG : G ∈ rawFrames D pad) : Bijective G := by
  obtain ⟨_,B,_,hB,_,hh⟩ := bounds D
  exact InvertibleFrames.bijective _ _ pad (fun i => length (D i)) hB hh G hG

omit [FiniteDimensional ℝ X] in
theorem bijective (F) (hF : F ∈ family D e pad) : Bijective F := by
  obtain ⟨G,hG,rfl⟩ := hF
  exact transport_bij e (invertible D pad _ hG)

variable [∀ i, MeasurableSpace (Y i)] [∀ i, BorelSpace (Y i)]

omit [Fintype I] [∀ i, FiniteDimensional ℝ (Y i)] [∀ i, BorelSpace (Y i)]
  [∀ i, MeasurableSpace (Y i)] in
theorem positive_digit [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
    (i : I) (a : A i) : 0 < digitLaw (D i).μ {a} := by
  rw [digitLaw_single]
  exact ENNReal.ofReal_pos.mpr ((D i).pos a)

theorem invariant {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [FiniteDimensional ℝ Z] [MeasurableSpace Z] [BorelSpace Z]
    (dim : ((∀ i, Y i) →L[ℝ] Z) → ℝ) (hl : LowerSemicontinuous dim)
    (hd : ∀ P : (∀ i, Y i) →L[ℝ] Z, FibreMeasure.exactLocal ((law D).map P) (dim P))
    (G) (hG : G ∈ rawFrames D pad) :
    ∀ Q, dim (Q.comp G) = dim Q := by
  classical
  letI : ∀ i, MeasurableSpace (A i) := fun _ => ⊤
  letI : ∀ i, MeasurableSingletonClass (A i) := fun _ => ⟨fun _ => trivial⟩
  obtain ⟨_,B,_,hB,_,hh⟩ := bounds D
  have hm : (BernoulliPrepend.addressLaw (fun i => digitLaw (D i).μ)).map
      (RealStopGeometry.eval (fun i => (D i).code)) = law D := law_eq D
  intro Q
  exact AddressFrames.on_actual_frames (fun i => digitLaw (D i).μ) (positive_digit D)
    (fun i => linear (D i)) (fun i => (D i).b) (fun i => (D i).code)
    (fun i => (D i).code_meas) (fun i => recursion (D i)) (fun i => (D i).step)
    (fun i => length (D i)) pad hB hh dim hl (fun P => by rw [hm]; exact hd P) Q G hG

theorem strict_family {k : ℕ} {P : X →L[ℝ] Target k}
    {dim : ((∀ i, Y i) →L[ℝ] (Fin k → ℝ)) → ℝ}
    {joint : ((∀ i, Y i) →L[ℝ] (Option (Fin k) → ℝ)) → ℝ}
    (hl : LowerSemicontinuous dim)
    (hd : ∀ Q : (∀ i, Y i) →L[ℝ] (Fin k → ℝ), FibreMeasure.exactLocal ((law D).map Q) (dim Q))
    (hj : LowerSemicontinuous joint)
    (hdj : ∀ Q : (∀ i, Y i) →L[ℝ] (Option (Fin k) → ℝ), FibreMeasure.exactLocal ((law D).map Q) (joint Q))
    (hs : Strict e P dim joint) :
    ∀ F ∈ family D e pad, Strict e (P.comp F) dim joint := by
  rintro _ ⟨G,hG,rfl⟩
  exact transported hs (invertible D pad G hG)
    (invariant D pad dim hl hd G hG) (invariant D pad joint hj hdj G hG)

#print axioms strict_family
end MovingLinks.Similarities
