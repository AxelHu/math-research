import ConditionalPowers.SharpExceptionEquality

/-! Exact exceptional planes of the original uniform-cube product.
The target volume in both alternatives is the intrinsic plane volume. -/

noncomputable section
namespace ConditionalPowers.SharpExceptionStatement

open Set MeasureTheory
open scoped ENNReal
open OriginalSharpModel OriginalSharpProductSource OriginalSharpPlaneObstruction
  OriginalGlobalSchubert SharpExceptionEquality

def alternative {Z Y : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [MeasurableSpace Z]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    [mY : MeasurableSpace Y] [bY : BorelSpace Y]
    (low : Prop) (P : Z →L[ℝ] Y) (B : Set Z) (ρ : Measure Z) : Prop :=
  (low ∧ volume (P '' B) = 0 ∧ ρ.map P ⟂ₘ volume) ∨
  (¬low ∧ 0 < volume (P '' B) ∧ ρ.map P ≪ volume)

/-- The condition means precisely that the cube directions fail to span
the target plane. No condition on the dimension of the scalar factor. -/
theorem dichotomy (a c d : ℕ) (N : Set ℝ) (σ : Measure ℝ) [IsProbabilityMeasure σ]
    (car : ∀ᵐ t ∂σ, t ∈ N) (nul : volume N = 0)
    (K : Submodule ℝ (X a c d)) (rk : Module.finrank ℝ K = a+1) :
    letI : MeasurableSpace K := borel K
    letI : BorelSpace K := ⟨rfl⟩
    let low := Module.finrank ℝ (K.starProjection.comp (cubeSpan a c d).subtypeL).range ≤ a
    alternative (Y:=K) (mY:=borel K) (bY:=⟨rfl⟩) low K.orthogonalProjection
      (carrier a c d N) (law a c d σ) := by
  letI : MeasurableSpace K := borel K
  letI : BorelSpace K := ⟨rfl⟩
  obtain ⟨hn,hs,hp⟩ := criterion a c d N σ car nul K rk
  by_cases h : K.starProjection ∈ variety (a+1) (cubeSpan a c d) a
  · exact Or.inl ⟨h.2,hn.mpr h,hp.mpr h⟩
  · exact Or.inr ⟨fun hr => h ⟨⟨K,rk,rfl⟩,hr⟩,pos_iff_ne_zero.mpr (mt hn.mp h),
      of_not_not (mt hs.mp h)⟩

#print axioms ConditionalPowers.SharpExceptionEquality.exact_locus
#print axioms dichotomy
end ConditionalPowers.SharpExceptionStatement
