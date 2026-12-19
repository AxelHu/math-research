import ConditionalPowers.OriginalSharpChartDimension
import ConditionalPowers.OriginalGlobalSchubert
import ConditionalPowers.OriginalOrthogonalReadout
import Mathlib.Tactic
noncomputable section
open Function Set
open scoped ENNReal
namespace ConditionalPowers.OriginalSharpIncidence
variable {T Y:Type*} [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
/-- The last output row on the cube's excess input directions. It imposes at most dim W scalar conditions, not k times that many. -/
def tests (f:Y→L[ℝ]ℝ) (W:Submodule ℝ T):(T→L[ℝ]Y)→ₗ[ℝ](W→ₗ[ℝ]ℝ) where
  toFun A:= (f.toLinearMap.comp A.toLinearMap).comp W.subtype
  map_add' a b:=by ext w;simp
  map_smul' c a:=by ext w;simp
theorem size (f:Y→L[ℝ]ℝ) (W:Submodule ℝ T):
    Module.finrank ℝ Y * Module.finrank ℝ T - Module.finrank ℝ W ≤ Module.finrank ℝ (tests f W).ker:=by
  have rk:Module.finrank ℝ (tests f W).range≤Module.finrank ℝ W:=by
    simpa [Module.finrank_linearMap] using (tests f W).range.finrank_le
  have kn:=(tests f W).finrank_range_add_finrank_ker
  rw [←(LinearMap.toContinuousLinearMap : (T→ₗ[ℝ]Y)≃ₗ[ℝ](T→L[ℝ]Y)).finrank_eq,Module.finrank_linearMap,mul_comm] at kn
  omega
variable {X:Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
/-- A rank-deficient family of honest Grassmann planes in the operator gap metric, of the required codimension or less. -/
theorem lower (H:X→L[ℝ]Y) (D:X→L[ℝ]T) (R:Y→L[ℝ]X) (S:T→L[ℝ]X)
    (hR:∀ y,H (R y)=y) (dR:∀ y,D (R y)=0) (dS:∀ t,D (S t)=t)
    (f:Y→L[ℝ]ℝ) (nf:f≠0) (V:Submodule ℝ X) (W:Submodule ℝ T)
    (hV:∀ v∈V,f (H v)=0) (dV:∀ v∈V,D v∈W):
    ((Module.finrank ℝ Y*Module.finrank ℝ T-Module.finrank ℝ W:ℕ):ℝ≥0∞) ≤
       dimH (OriginalGlobalSchubert.variety (Module.finrank ℝ Y) V (Module.finrank ℝ Y-1)):=by
  let A:=(tests f W).ker
  let Q:=fun a:A=>H+a.val.comp D
  have small:=OriginalSharpChartDimension.lower H D R S hR dR dS A
  refine (Nat.cast_le.mpr (size f W)).trans (small.trans (dimH_mono ?_))
  rintro P ⟨a,rfl⟩
  have onto:Surjective (Q a):=fun y=>⟨R y,by change H (R y)+a.val (D (R y))=y;rw [hR,dR,map_zero,add_zero]⟩
  obtain ⟨e,-⟩:=OriginalOrthogonalReadout.factor (Q a) onto
  refine ⟨⟨(Q a).kerᗮ,e.toLinearEquiv.finrank_eq,rfl⟩,?_⟩
  change Module.finrank ℝ ((Q a).kerᗮ.starProjection.comp V.subtypeL).range≤_
  rw [OriginalGlobalSchubert.chart_rank]
  have sub:((Q a).comp V.subtypeL).range≤f.ker:=by
    rintro y ⟨v,rfl⟩
    have van:=LinearMap.congr_fun (show tests f W a.val=0 from a.property) ⟨D v,dV _ v.property⟩
    change f (a.val (D v))=0 at van
    change f (H v + a.val (D v))=0
    rw [map_add,hV _ v.property,van,add_zero]
  have fk:f.ker<⊤:=lt_top_iff_ne_top.mpr (fun h=>nf (by ext x;exact (show x∈f.ker by rw [h];trivial)))
  have less:=Submodule.finrank_lt_finrank_of_lt fk
  rw [finrank_top] at less
  have le:=Submodule.finrank_mono sub
  omega
#print axioms size
#print axioms lower
end ConditionalPowers.OriginalSharpIncidence
