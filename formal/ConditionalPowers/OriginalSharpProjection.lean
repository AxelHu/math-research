import ConditionalPowers.OriginalSharpModel
import ConditionalPowers.OriginalSharpPlaneObstruction
import Mathlib.Tactic
noncomputable section
open Function Set Filter Topology MeasureTheory
open scoped ENNReal
namespace ConditionalPowers.OriginalSharpProjection
open OriginalSharpModel OriginalSharpPlaneObstruction
def axis (a c d:ℕ):X a c d:=(split a c d).symm ((0,1),(0,0))
def put (a c d:ℕ) (z:(E a×E c)×ℝ):X a c d:=injectCube a c d z.1+z.2 • axis a c d
/-- No regularity of the scalar factor beyond zero Lebesgue measure is needed for the entire sharp-codimension set of exceptional planes. Both measure and set failure hold for the very same planes. -/
theorem sharp (a c d:ℕ) (U:Set (E a×E c)) (N:Set ℝ) (zN:volume N=0)
    (μ:Measure (X a c d)) (mass:0<μ (put a c d '' (U×ˢN))):
    let B:=put a c d '' (U×ˢN)
    ∃ V:Submodule ℝ (X a c d),Module.finrank ℝ V=a+c ∧
      dimH (OriginalGlobalSchubert.variety (a+1) V a)=(((a+1)*(c+d)-c:ℕ):ℝ≥0∞) ∧
      ∀ P∈OriginalGlobalSchubert.variety (a+1) V a,∃ K:Submodule ℝ (X a c d),
        Module.finrank ℝ K=a+1 ∧ P=K.starProjection ∧ NullImage K B ∧ Singular K μ:=by
  intro B
  refine ⟨cubeSpan a c d,cube_rank a c d,dimension a c d,?_⟩
  have sub:∀ x∈B,∃ v∈cubeSpan a c d,∃ t∈N,x=v+t • axis a c d:=by
    rintro _ ⟨⟨x,t⟩,⟨_,h⟩,rfl⟩
    exact ⟨_,⟨x,rfl⟩,t,h,rfl⟩
  simpa using bad (k:=a+1) (Nat.succ_pos _) (cubeSpan a c d) (axis a c d) N zN B sub μ mass
theorem actual (a c d:ℕ) (U:Set (E a×E c)) (N:Set ℝ) (zN:volume N=0)
    (m:Measure (E a×E c)) [IsProbabilityMeasure m] (σ:Measure ℝ) [IsProbabilityMeasure σ]
    (carry:∀ᵐ x ∂m,x∈U) (scalar:∀ᵐ y ∂σ,y∈N):
    let G:=put a c d
    let ρ:=(m.prod σ).map G
    let B:=G '' (U×ˢN)
    ∃ V:Submodule ℝ (X a c d),Module.finrank ℝ V=a+c ∧
      dimH (OriginalGlobalSchubert.variety (a+1) V a)=(((a+1)*(c+d)-c:ℕ):ℝ≥0∞) ∧
      ∀ P∈OriginalGlobalSchubert.variety (a+1) V a,∃ K:Submodule ℝ (X a c d),
        Module.finrank ℝ K=a+1 ∧ P=K.starProjection ∧ NullImage K B ∧ Singular K ρ:=by
  intro G ρ B
  have cont:Continuous G:=((injectCube a c d).continuous_of_finiteDimensional.comp continuous_fst).add (continuous_snd.smul continuous_const)
  have h:m U=1:=by rw [←measure_univ (μ:=m)];exact measure_congr (eventuallyEq_univ.mpr carry)
  have j:σ N=1:=by rw [←measure_univ (μ:=σ)];exact measure_congr (eventuallyEq_univ.mpr scalar)
  have mass:(m.prod σ) (U×ˢN)=1:=by rw [Measure.prod_prod,h,j,mul_one]
  apply sharp a c d U N zN ρ
  exact (show (0:ℝ≥0∞)<1 from zero_lt_one).trans_le (mass ▸ Measure.le_map_apply_image (μ:=m.prod σ) cont.measurable.aemeasurable (U×ˢN))
#print axioms sharp
#print axioms actual
end ConditionalPowers.OriginalSharpProjection
