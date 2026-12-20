import ConditionalPowers.OriginalGraphFamilySource
import ConditionalPowers.OriginalSourceMembers
import Mathlib.Tactic
noncomputable section
open Set Function MeasureTheory
open scoped NNReal ENNReal
namespace ConditionalPowers.OriginalSourceFamilies
open OriginalChartStrictness OriginalGraphArity OriginalGeometricGraph OriginalMixedStarEdges FibreMeasure NormalizedWordOperator
variable {F Y:Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [MeasurableSpace Y]
/-- The original upstream linear tests for just one approximating law, independently of all pin systems. No geometric marginal, zero-set, fibre or absolute-continuity conclusion is a field. -/
structure SectionData (B:Member F) (O:Set F) (G:F→Y) (K:ℕ) (t:ℝ) where
  i:Type
  [count:Countable i]
  U:i→Submodule ℝ F
  whole:i
  whole_top:U whole=⊤
  h:i→ℝ
  zero:h whole=0
  pos:∀ j,j≠whole→0<h j
  test:∀ j,∃ x∈B.move ⁻¹' O,t≤rk (fderiv ℝ (G ∘ B.move) x) (U j)+h j
  dims:∀ v:ℕ,v+1≤K→Nonempty (Data (v+1) B.base.raw B.base.e (frames B.base.L B.base.d B.base.pad) U h)
  r:ℝ
  source:exactLocal B.base.raw r
  observed:exactLocal (B.raw O G) t
attribute [instance] SectionData.count
set_option maxHeartbeats 1600000 in
theorem Member.star {v K:ℕ} (P:Fin (v+1)→Member F) (C:Member F) {O:Set F} (ou:IsOpen O) (conn:IsPreconnected O) (ne:O.Nonempty)
    {G:F→Y} (mg:Measurable G) (an:AnalyticOnNhd ℝ G O) (edge:Fin (v+1)→Edge Y) {t:ℝ}
    (D:SectionData C O G K t) (kbound:v+1≤K) (large:(K:ℝ)<t):
    Source edge (fun j=>(P j).law O G) (C.law O G) t:=by
  have lt:((v+1:ℕ):ℝ)<t:=(by exact_mod_cast kbound : ((v+1:ℕ):ℝ)≤K).trans_lt large
  have rklt:v+1<Module.finrank ℝ F:=by
    obtain ⟨z,_,rankz⟩:=D.test D.whole
    rw [D.zero,add_zero] at rankz
    have b:rk (fderiv ℝ (G ∘ C.move) z) (D.U D.whole)≤Module.finrank ℝ F:=
      (LinearMap.finrank_range_le _).trans (Submodule.finrank_le _)
    have bd:((v+1:ℕ):ℝ)<(Module.finrank ℝ F:ℝ):=lt.trans_le (rankz.trans (by exact_mod_cast b))
    exact_mod_cast bd
  have anC:AnalyticOnNhd ℝ (G ∘ C.move) (C.move ⁻¹' O):=fun z hz=>(an _ hz).comp (C.forward z)
  obtain ⟨A⟩:=D.dims v kbound
  have step:=Source.family (fun j=>(P j).base) C.base (C.move ⁻¹' O) (ou.preimage C.move.continuous)
    (C.move.isPreconnected_preimage.mpr conn) (ne.preimage' (fun y _=>C.move.surjective y)) (G ∘ C.move) (mg.comp C.move.measurable) anC
    (fun j=>Member.relative (P j) C) (fun j=>Member.analytic_relative _ _) edge rklt D.U D.whole D.whole_top D.h D.zero D.pos t D.r lt D.test A D.source D.observed (fun j=>(P j).weight) C.weight
  rw [C.law_eq ou mg]
  simpa only [Member.pin_eq,Member.raw] using step
#print axioms Member.star
end ConditionalPowers.OriginalSourceFamilies
