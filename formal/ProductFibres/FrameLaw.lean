import ProductFibres.Blocks
import ProductFibres.SimilarityDimension

/-! Lemma 3.1. Invariant product laws and two cited dimension results
suffice. There is no assumption of separation, or of uniform prefix
lengths, and no hypothesis of frame invariance for the dimension. -/
noncomputable section
namespace ProductFibres.Blocks
open ConditionalPowers.FibreMeasure MeasureTheory
open scoped ENNReal

variable {I : Type*} [Fintype I] {X : I → Type*}
  [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℝ (X i)]
  [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
  [∀ i, SecondCountableTopology (X i)]
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [MeasurableSpace Y]
  [BorelSpace Y] [SecondCountableTopology Y] [HasBesicovitchCovering Y]
  {J : I → Type*} [∀ i, Fintype (J i)]
  (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
  (p : ∀ i, J i → ℝ≥0∞) (hp : ∀ i a, 0 < p i a)
  (A : ∀ i, J i → X i ≃L[ℝ] X i) (b : ∀ i, J i → X i)
  (hs : ∀ i, μ i = ∑ a, p i a • (μ i).map (fun z => b i a + A i a z))
  (D : ((∀ i, X i) →L[ℝ] Y) → ℝ)
  (hex : ∀ P : (∀ i, X i) →L[ℝ] Y, exactLocal ((Measure.pi μ).map P) (D P))
  (hl : LowerSemicontinuous D)

include hex hs hp in
theorem letter_dimension [DecidableEq I] (g : Frame (∀ i, X i)) (hg : g ∈ letters A)
    (P : (∀ i, X i) →L[ℝ] Y) : D (P.comp g.val) = D P := by
  rcases hg with ⟨i,a,rfl⟩ | ⟨r,hr,rfl⟩
  · let f := fun a (z : X i) => b i a + A i a z
    have hf : ∀ a, Measurable (f a) :=
      fun a => (continuous_const.add (A i a).continuous).measurable
    let Q := P.comp (arm i (A i a)).val
    refine Slopes.through_prefix (μ:=Measure.pi μ) P Q P.continuous.measurable Q.continuous.measurable
      (Arm.act i (f a)) (Arm.measurable i (hf a))
      (Arm.dominated μ i (p i) f hf (hs i) a (hp i a))
      (P (Pi.single i (b i a))) zero_lt_one ?_ (hex P) (hex Q)
    intro x
    rw [show Arm.act i (f a) x = _ from affine i (A i a) (b i a) x,map_add,one_smul]
    rfl
  · let Q := P.comp (dilation _ r hr).val
    symm
    refine Slopes.through_prefix (μ:=Measure.pi μ) Q P Q.continuous.measurable P.continuous.measurable
      id measurable_id (by rw [Measure.map_id]) 0 hr ?_ (hex Q) (hex P)
    intro x
    change P (r • x) = 0 + r • P x
    rw [zero_add,map_smul]

include hex hs hp hl in
/-- The closure is computed in operator norm. Only its invertible
elements are used, so no separate convergence of inverses is required. -/
theorem frame_dimension [∀ i, CompleteSpace (X i)]
    (g : Frame (∀ i, X i))
    (hg : g.val ∈ closure (Units.val '' (Subgroup.closure (prefixes A) : Set _)))
    (P : (∀ i, X i) →L[ℝ] Y) : D (P.comp g.val) = D P := by
  classical
  have hm : g ∈ closure (Subgroup.closure (letters A) : Set _) := by
    rw [Units.isOpenEmbedding_val.isEmbedding.closure_eq_preimage_closure_image]
    exact closure_mono (Set.image_mono (group_le A)) hg
  exact frame_invariance (fun Q h => Q.comp h.val) (fun _ => rfl)
    (fun _ _ _ => rfl) D (fun Q =>
      hl.comp ((continuous_const (y:=Q)).clm_comp Units.continuous_val))
    (letters A) (letter_dimension μ p hp A b hs D hex) hm P

end ProductFibres.Blocks
