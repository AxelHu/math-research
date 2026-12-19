import ConditionalPowers.OriginalSourceFamilies
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic
noncomputable section
open Set Function MeasureTheory
open scoped NNReal
namespace ConditionalPowers.OriginalSourceFamilies
variable {F:Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
/-- One original compact-source approximation with a possibly different system and analytic reparametrization of the common domain. The cited affine transformations are special cases. -/
structure Member (F:Type) [NormedAddCommGroup F] [NormedSpace ℝ F] where
  base:Base F
  move:F≃ₜF
  forward:∀ x,AnalyticAt ℝ move x
  backward:∀ x,AnalyticAt ℝ move.symm x
  weight:ℝ≥0
  positive:0<weight
namespace Member
variable [MeasurableSpace F] [BorelSpace F] {Y:Type*} [MeasurableSpace Y]
def law (B:Member F) (O:Set F) (G:F→Y):Measure Y:=
  (B.weight • B.base.inSpace.restrict (B.move ⁻¹' O)).map (G ∘ B.move)
instance (B:Member F) (O:Set F) (G:F→Y):IsFiniteMeasure (B.law O G):=
  inferInstanceAs (IsFiniteMeasure ((B.weight • B.base.inSpace.restrict (B.move ⁻¹' O)).map (G ∘ B.move)))
def raw (B:Member F) (O:Set F) (G:F→Y):Measure Y:=
  (B.base.raw.restrict (B.base.e ⁻¹' (B.move ⁻¹' O))).map ((G ∘ B.move) ∘ B.base.e)
instance (B:Member F) (O:Set F) (G:F→Y):IsFiniteMeasure (B.raw O G):=
  inferInstanceAs (IsFiniteMeasure ((B.base.raw.restrict (B.base.e ⁻¹' (B.move ⁻¹' O))).map ((G ∘ B.move) ∘ B.base.e)))
theorem law_eq (B:Member F) {O:Set F} (ou:IsOpen O) {G:F→Y} (mg:Measurable G):B.law O G=B.weight • B.raw O G:=by
  rw [law,Measure.map_smul,Base.inSpace,Measure.restrict_map B.base.e.continuous.measurable (ou.preimage B.move.continuous).measurableSet,
    Measure.map_map (mg.comp B.move.measurable) B.base.e.continuous.measurable,raw]
omit [MeasurableSpace F] [BorelSpace F] in
def relative (P C:Member F):F≃ₜF:=P.move.trans C.move.symm
omit [MeasurableSpace F] [BorelSpace F] in
theorem analytic_relative (P C:Member F) (x:F):AnalyticAt ℝ (relative P C) x:=(C.backward _).comp (P.forward _)
omit [BorelSpace F] in
/-- Re-express an independently normalized original pin law in the centre's coordinates, with the correct side of every preimage. -/
theorem pin_eq (P C:Member F) (O:Set F) (G:F→Y):
    (P.weight • P.base.inSpace.restrict (relative P C ⁻¹' (C.move ⁻¹' O))).map ((G ∘ C.move) ∘ relative P C)=P.law O G:=by
  have seteq:relative P C ⁻¹' (C.move ⁻¹' O)=P.move ⁻¹' O:=by ext x;simp [relative]
  have eq:((G ∘ C.move) ∘ relative P C)=G ∘ P.move:=by funext x;simp [relative]
  rw [seteq,eq,law]
#print axioms pin_eq
end Member
end ConditionalPowers.OriginalSourceFamilies
