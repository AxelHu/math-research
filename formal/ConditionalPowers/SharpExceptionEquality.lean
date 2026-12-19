import ConditionalPowers.SharpCubeDensity
import Mathlib.Analysis.InnerProductSpace.Positive

/-!
For the original cube product all three exceptional sets coincide with the
rank-drop variety. The scalar law may be any probability carried by a
Lebesgue null set. No scalar regularity or dimension hypothesis is used.
-/

noncomputable section
namespace ConditionalPowers.SharpExceptionEquality

open Set Function MeasureTheory Filter
open scoped ENNReal
open OriginalSharpModel OriginalSharpProjection OriginalSharpCarrier
  OriginalSharpProductSource OriginalSharpPlaneObstruction OriginalGlobalSchubert

section NullImage

variable {Z U Y : Type*} [MeasurableSpace Z]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  [MeasurableSpace U] [BorelSpace U]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [mY : MeasurableSpace Y] [bY : BorelSpace Y]

def perpFor (P : U →L[ℝ] Y) (ρ : Measure U) : Prop :=
  ρ.map P ⟂ₘ volume

/-- Mutual singularity with the intrinsic volume of the target plane. -/
def Perpendicular (K : Submodule ℝ U) (ρ : Measure U) : Prop :=
  letI : MeasurableSpace K := borel K
  letI : BorelSpace K := ⟨rfl⟩
  perpFor (Y:=K) (mY:=borel K) (bY:=⟨rfl⟩) K.orthogonalProjection ρ

omit [FiniteDimensional ℝ U] in
/-- Nullity of an image gives mutual singularity for a carried source.
The carrier need not be measurable. Enlarge its image before pushing. -/
theorem carried (μ : Measure Z) (f : Z → U) (mf : Measurable f)
    (P : U →L[ℝ] Y) (B : Set U) (hB : ∀ᵐ z ∂μ, f z ∈ B) (hz : nullFor P B) :
    perpFor P (μ.map f) := by
  let S := toMeasurable volume (P '' B)
  have ms : MeasurableSet S := measurableSet_toMeasurable ..
  have hs : volume S = 0 := (measure_toMeasurable _).trans hz
  have hm : ∀ᵐ z ∂μ, (P ∘ f) z ∈ S :=
    hB.mono fun _ h => subset_toMeasurable _ _ (mem_image_of_mem P h)
  refine ⟨Sᶜ,ms.compl,?_,by simpa using hs⟩
  rw [Measure.map_map P.continuous.measurable mf,
      Measure.map_apply (P.continuous.measurable.comp mf) ms.compl]
  exact ae_iff.mp hm

omit [FiniteDimensional ℝ U] in
theorem not_ac (ρ : Measure U) [IsProbabilityMeasure ρ] (P : U →L[ℝ] Y)
    (hp : perpFor P ρ) : singFor P ρ := by
  haveI : IsProbabilityMeasure (ρ.map P) :=
    Measure.isProbabilityMeasure_map P.continuous.measurable.aemeasurable
  intro hac
  exact (NeZero.ne (ρ.map P)) (Measure.eq_zero_of_absolutelyContinuous_of_mutuallySingular hac hp)

end NullImage

/-- Outside the rank-drop variety, the restriction of the orthogonal
projection to the cube directions already surjects onto the plane. -/
theorem onto (a c d : ℕ) (K : Submodule ℝ (X a c d))
    (rk : Module.finrank ℝ K = a+1)
    (hout : K.starProjection ∉ variety (a+1) (cubeSpan a c d) a) :
    Surjective (K.orthogonalProjection.comp (injectCube a c d).toContinuousLinearMap) := by
  let V := cubeSpan a c d
  let W := (K.starProjection.comp V.subtypeL).range
  have hle : W ≤ K := by
    rintro _ ⟨v,rfl⟩
    exact (K.orthogonalProjection v.val).property
  have hw : a < Module.finrank ℝ W := lt_of_not_ge fun h => hout ⟨⟨K,rk,rfl⟩,h⟩
  have he : W = K := Submodule.eq_of_le_of_finrank_le hle (by omega)
  intro y
  have hy : y.val ∈ W := by rw [he]; exact y.property
  obtain ⟨v,hv⟩ := hy
  obtain ⟨x,hx⟩ := v.property
  refine ⟨x,Subtype.ext ?_⟩
  change K.starProjection (injectCube a c d x) = y.val
  rw [hx]
  exact hv

/-- Pointwise classification on genuine planes. The last clause uses
mutual singularity, which is stronger than failure of absolute continuity. -/
theorem criterion (a c d : ℕ) (N : Set ℝ) (σ : Measure ℝ) [IsProbabilityMeasure σ]
    (car : ∀ᵐ t ∂σ, t ∈ N) (nul : volume N = 0)
    (K : Submodule ℝ (X a c d)) (rk : Module.finrank ℝ K = a+1) :
    let B := carrier a c d N
    let ρ := law a c d σ
    let D := variety (a+1) (cubeSpan a c d) a
    (NullImage K B ↔ K.starProjection ∈ D) ∧
    (Singular K ρ ↔ K.starProjection ∈ D) ∧
    (Perpendicular K ρ ↔ K.starProjection ∈ D) := by
  intro B ρ D
  letI : MeasurableSpace K := borel K
  letI : BorelSpace K := ⟨rfl⟩
  let μ := (boxLaw a c).prod σ
  let f := embed a c d
  have hm : ∀ᵐ z ∂μ, z ∈ (box a c ×ˢ N) := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ:=boxLaw a c) (ν:=σ)).ae
        (boxData a c).2.1,
      (Measure.quasiMeasurePreserving_snd (μ:=boxLaw a c) (ν:=σ)).ae car]
      with z hx ht
    exact ⟨hx,ht⟩
  have pos : 0 < ρ B := by
    have h : μ (box a c ×ˢ N) = 1 := by
      rw [← measure_univ (μ:=μ)]
      exact measure_congr (eventuallyEq_univ.mpr hm)
    have hle := Measure.le_map_apply_image (μ:=μ) f.continuous.measurable.aemeasurable
      (box a c ×ˢ N)
    rw [h] at hle
    exact zero_lt_one.trans_le hle
  have drop : K.starProjection ∈ D → NullImage K B := by
    intro h
    have sub : ∀ x ∈ B, ∃ v ∈ cubeSpan a c d, ∃ t ∈ N, x = v + t • axis a c d := by
      rintro _ ⟨⟨x,t⟩,⟨_,ht⟩,rfl⟩
      exact ⟨_,⟨x,rfl⟩,t,ht,rfl⟩
    obtain ⟨L,_,he,hz,_⟩ := bad (k:=a+1) (Nat.succ_pos _) (cubeSpan a c d)
      (axis a c d) N nul B sub ρ pos h
    obtain rfl := Submodule.starProjection_inj.mp he
    exact hz
  have ms : NullImage K B → Perpendicular K ρ := fun hz =>
    carried (Y:=K) (mY:=borel K) (bY:=⟨rfl⟩) μ f f.continuous.measurable
      K.orthogonalProjection B (hm.mono fun _ h => mem_image_of_mem f h) hz
  have fail : Perpendicular K ρ → Singular K ρ :=
    not_ac (Y:=K) (mY:=borel K) (bY:=⟨rfl⟩) ρ K.orthogonalProjection
  have inside : Singular K ρ → K.starProjection ∈ D := by
    intro h
    by_contra ho
    exact h (SharpCubeDensity.full (Y:=K) (mY:=borel K) (bY:=⟨rfl⟩)
      a c d σ K.orthogonalProjection (onto a c d K rk ho))
  exact ⟨⟨inside ∘ fail ∘ ms,drop⟩,⟨inside,fail ∘ ms ∘ drop⟩,⟨inside ∘ fail,ms ∘ drop⟩⟩

/-- Exact Hausdorff dimension and equality of the three actual loci in the
operator metric, including the cases c = 0 and d = 0. -/
theorem exact_locus (a c d : ℕ) (N : Set ℝ) (σ : Measure ℝ) [IsProbabilityMeasure σ]
    (car : ∀ᵐ t ∂σ, t ∈ N) (nul : volume N = 0) :
    let B := carrier a c d N
    let ρ := law a c d σ
    let D := variety (a+1) (cubeSpan a c d) a
    let planes := fun T : Submodule ℝ (X a c d) → Prop =>
      {P | ∃ K : Submodule ℝ (X a c d), Module.finrank ℝ K = a+1 ∧ P = K.starProjection ∧ T K}
    dimH D = (((a+1)*(c+d)-c : ℕ) : ℝ≥0∞) ∧
    planes (fun K => NullImage K B) = D ∧
    planes (fun K => Singular K ρ) = D ∧
    planes (fun K => Perpendicular K ρ) = D := by
  intro B ρ D planes
  have eq (T : Submodule ℝ (X a c d) → Prop)
      (he : ∀ K : Submodule ℝ (X a c d), Module.finrank ℝ K = a+1 → (T K ↔ K.starProjection ∈ D)) :
      planes T = D := by
    ext P
    constructor
    · rintro ⟨K,rk,rfl,h⟩
      exact (he K rk).mp h
    · rintro ⟨⟨K,rk,rfl⟩,hr⟩
      exact ⟨K,rk,rfl,(he K rk).mpr ⟨⟨K,rk,rfl⟩,hr⟩⟩
  have h := criterion a c d N σ car nul
  exact ⟨dimension a c d,eq _ fun K rk => (h K rk).1,eq _ fun K rk => (h K rk).2.1,
    eq _ fun K rk => (h K rk).2.2⟩

end ConditionalPowers.SharpExceptionEquality
