import ConditionalPowers.OriginalGlobalSchubert
import ConditionalPowers.OriginalSharpNullProjection
import Mathlib.Tactic
noncomputable section
open Function Set MeasureTheory
open scoped ENNReal
namespace ConditionalPowers.OriginalSharpPlaneObstruction
variable {X:Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
variable {F:Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [mF:MeasurableSpace F] [bF:BorelSpace F]
def nullFor (P:X→L[ℝ]F) (B:Set X):Prop:=volume (P '' B)=0
def singFor (P:X→L[ℝ]F) (μ:Measure X):Prop:=¬μ.map P≪volume
def NullImage (K:Submodule ℝ X) (B:Set X):Prop:=
  letI : MeasurableSpace K:=borel K
  letI : BorelSpace K:=⟨rfl⟩
  nullFor (F:=K) (mF:=borel K) (bF:=⟨rfl⟩) K.orthogonalProjection B
def Singular (K:Submodule ℝ X) (μ:Measure X):Prop:=
  letI : MeasurableSpace K:=borel K
  letI : BorelSpace K:=⟨rfl⟩
  singFor (F:=K) (mF:=borel K) (bF:=⟨rfl⟩) K.orthogonalProjection μ
omit [FiniteDimensional ℝ X] in
theorem badFor (P:X→L[ℝ]F) (V:Submodule ℝ X) (u:X) (N:Set ℝ) (zN:volume N=0) (B:Set X)
    (sub:∀ x∈B,∃ v∈V,∃ c∈N,x=v+c • u) (μ:Measure X) (pos:0<μ B) (low:Module.finrank ℝ (P.comp V.subtypeL).range<Module.finrank ℝ F):
    nullFor P B ∧ singFor P μ:=by
  have z:=OriginalSharpNullProjection.null P V u N zN B sub low
  exact ⟨z,fun ac=>pos.not_ge ((Measure.le_map_apply_image (μ:=μ) P.continuous.measurable.aemeasurable B).trans_eq (ac z))⟩
/-- All these actual k-planes have zero k-volume image and fail absolute continuity for any source giving the model positive mass. Not nullity in the larger ambient dimension. -/
theorem bad {k:ℕ} (hk:0<k) (V:Submodule ℝ X) (u:X) (N:Set ℝ) (zN:volume N=0)
    (B:Set X) (sub:∀ x∈B,∃ v∈V,∃ c∈N,x=v+c • u) (μ:Measure X) (pos:0<μ B):
    OriginalGlobalSchubert.variety k V (k-1)⊆{P|∃ K:Submodule ℝ X,Module.finrank ℝ K=k ∧ P=K.starProjection ∧ NullImage K B ∧ Singular K μ}:=by
  rintro P ⟨⟨K,rk,rfl⟩,h⟩
  letI : MeasurableSpace K:=borel K
  letI : BorelSpace K:=⟨rfl⟩
  have ker:(K.orthogonalProjection.comp V.subtypeL).ker=(K.starProjection.comp V.subtypeL).ker:=by
    ext v
    change K.orthogonalProjection v=0 ↔ (K.orthogonalProjection v:X)=0
    exact ⟨fun g=>congrArg Subtype.val g,fun g=>Subtype.ext g⟩
  have l:=(K.orthogonalProjection.comp V.subtypeL).toLinearMap.finrank_range_add_finrank_ker
  have r:=(K.starProjection.comp V.subtypeL).toLinearMap.finrank_range_add_finrank_ker
  rw [ker] at l
  have low:Module.finrank ℝ (K.orthogonalProjection.comp V.subtypeL).range<Module.finrank ℝ K:=by omega
  exact ⟨K,rk,rfl,badFor (F:=K) (mF:=borel K) (bF:=⟨rfl⟩) K.orthogonalProjection V u N zN B sub μ pos low⟩
#print axioms bad
end ConditionalPowers.OriginalSharpPlaneObstruction
