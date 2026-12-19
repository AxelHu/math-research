import ConditionalPowers.InvertibleFrames
import ProductFibres.SimilarityDimension
import ProductFibres.Frames
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace

noncomputable section
namespace ConditionalPowers.AddressFrames
open ProductFibres MeasureTheory Filter Set Metric Topology ConditionalPowers ConditionalPowers.FibreMeasure
open ConditionalPowers.OrdinaryStop ConditionalPowers.TransferStops
  ConditionalPowers.BernoulliPrepend ConditionalPowers.NormalizedWordOperator
  ConditionalPowers.StoppedAffineProduct ConditionalPowers.RealStopGeometry
open scoped ENNReal

/-- Lower semicontinuity closes both directions on the group of units. -/
theorem ambient {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (S : Set (X →L[ℝ] X)) (hi : ∀ g ∈ closure S, Function.Bijective g)
    (D : (X →L[ℝ] Y) → ℝ) (hl : LowerSemicontinuous D)
    (he : ∀ g ∈ S, ∀ P, D (P.comp g) = D P)
    (P : X →L[ℝ] Y) (g : X →L[ℝ] X) (hg : g ∈ closure S) :
    D (P.comp g) = D P := by
  let T : Set (X →L[ℝ] X)ˣ := Units.val ⁻¹' S
  let u (F : X →L[ℝ] X) (hF : F ∈ closure S) : (X →L[ℝ] X)ˣ :=
    (LinearEquiv.ofBijective F.toLinearMap (hi F hF)).toContinuousLinearEquiv.toUnit
  have hm : u g hg ∈ closure (Subgroup.closure T : Set _) := by
    rw [Units.isOpenEmbedding_val.isEmbedding.closure_eq_preimage_closure_image]
    have hs : S ⊆ Units.val '' (Subgroup.closure T : Set _) :=
      fun F hF => ⟨u F (subset_closure hF),Subgroup.subset_closure (show u F (subset_closure hF) ∈ T from hF),rfl⟩
    exact closure_mono hs hg
  exact frame_invariance (fun Q h => Q.comp h.val) (fun _ => rfl)
    (fun _ _ _ => rfl) D (fun Q =>
      hl.comp ((continuous_const (y:=Q)).clm_comp Units.continuous_val))
    T (fun F hF => he F.val hF) hm P

variable {I : Type*} [Fintype I] [DecidableEq I] {A : I → Type*}
    [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
    (p : ∀ i, Measure (A i)) [∀ i, IsProbabilityMeasure (p i)] (hp : ∀ i a, 0 < p i {a})

include hp in
theorem positive_stop (d : ∀ i, A i → ℝ) (s : I → ℝ) (N : I → ℕ)
    (hN : ∀ i x, s i ≤ elapsed (d i) x (N i)) (pad : ∀ i, A i) (z : Addr A) :
    let W := read d s N hN pad
    let k := fun i => (W z i).1.val
    (addressLaw p).map (prepend k z) ≪ addressLaw p := by
  intro W k
  let C := W ⁻¹' {W z}
  have hC : MeasurableSet C := (measurable_read _ _ _ _ _) (measurableSet_singleton _)
  have hpos : 0 < addressLaw p C := by
    rw [addressLaw,Measure.map_apply BernoulliPrepend.measurable_curry hC]
    exact ClockPositiveSupport.readClock_fiber_pos p hp d s N hN pad (fun q => z q.1 q.2)
  have hle : addressLaw p C • (addressLaw p).map (prepend k z) ≤ addressLaw p :=
    (stopped_law p d s N hN pad z).symm.le.trans Measure.restrict_le_self
  exact (Measure.absolutelyContinuous_smul hpos.ne').trans
    (Measure.absolutelyContinuous_of_le hle)

variable {T : I → Type*} [∀ i, NormedAddCommGroup (T i)] [∀ i, NormedSpace ℝ (T i)]
    [∀ i, FiniteDimensional ℝ (T i)] [∀ i, MeasurableSpace (T i)] [∀ i, BorelSpace (T i)]

include hp in
/-- Discharge the frame input of StrictTailPhysicalBand.from_prefix
on its *own* address law and actual normalized stopped-word operators. -/
theorem on_actual_frames {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
    (L : ∀ i, A i → T i →L[ℝ] T i) (b : ∀ i, A i → T i)
    (code : ∀ i, (ℕ → A i) → T i) (hm : ∀ i, Measurable (code i))
    (rec : ∀ i x, code i x = b i (x 0) + L i (x 0) (code i (fun j => x (j+1))))
    (d : ∀ i, A i → ℝ) (hL : ∀ i a x, ‖L i a x‖ = Real.exp (-d i a) * ‖x‖)
    (pad : ∀ i, A i) {B : ℝ} (hB : 0 ≤ B) (hmax : ∀ i a, d i a ≤ B)
    (D : ((∀ i, T i) →L[ℝ] Y) → ℝ) (hl : LowerSemicontinuous D)
    (hex : ∀ P : (∀ i, T i) →L[ℝ] Y,
      exactLocal (((addressLaw p).map (eval code)).map P) (D P)) :
    ∀ P G, G ∈ closure (frames L d pad) → D (P.comp G) = D P := by
  apply ambient _ (InvertibleFrames.bijective L d pad hL hB hmax) D hl
  rintro _ ⟨M,hM,N,hN,z,rfl⟩ P
  let W := read d (fun _ => Real.log M) N hN pad
  let k := fun i => (W z i).1.val
  let G := op L M N pad (W z)
  let E := eval code
  have he : Measurable E :=
    measurable_pi_lambda _ fun i => (hm i).comp (measurable_pi_apply i)
  have hv (Q : (∀ i, T i) →L[ℝ] Y) :
      exactLocal ((addressLaw p).map (Q ∘ E)) (D Q) := by
    rw [← Measure.map_map Q.continuous.measurable he]
    exact hex Q
  have hm' : 0 < M := zero_lt_one.trans_le hM
  refine Slopes.through_prefix (μ:=addressLaw p) (P ∘ E) (P.comp G ∘ E)
    (P.continuous.measurable.comp he) ((P.comp G).continuous.measurable.comp he)
    (prepend k z) (measurable_prepend k z) (positive_stop p hp d _ N hN pad z)
    (P (shift L b N pad (W z))) (inv_pos.mpr hm') ?_ (hv P) (hv (P.comp G))
  intro x
  have hx : E (prepend k z x) = shift L b N pad (W z) + M⁻¹ • G (E x) :=
    RealStopGeometry.prepended L b code rec d _ N hN pad z x M hm'.ne'
  rw [Function.comp_apply,hx,map_add,map_smul]
  rfl

end ConditionalPowers.AddressFrames
