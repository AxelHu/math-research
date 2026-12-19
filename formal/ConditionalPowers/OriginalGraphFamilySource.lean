import ConditionalPowers.OriginalFamilyGroups
import ConditionalPowers.OriginalGraphProductSource
import ConditionalPowers.OriginalGraphArity
import Mathlib.Tactic
noncomputable section
open Set MeasureTheory Function Real
open scoped ENNReal NNReal
namespace ConditionalPowers.OriginalGeometricGraph
open OriginalSourceFamilies OriginalStarMotion OriginalMixedStarEdges FibreMeasure NormalizedWordOperator OriginalChartStrictness
variable {F Y:Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [MeasurableSpace Y]
set_option maxHeartbeats 2300000 in
/-- One centre system and *any* finite list of systems for the initial or earlier vertices. All real groupings, true pin marginal laws and scalar zero tests are constructed; in particular the caller need not re-exhibit a product IFS at every step of a graph. -/
theorem Source.family {n:ℕ} (P:Fin (n+1)→Base F) (C:Base F)
    (O:Set F) (oO:IsOpen O) (con:IsPreconnected O) (ne:O.Nonempty)
    (G:F→Y) (mg:Measurable G) (an:AnalyticOnNhd ℝ G O)
    (S:Fin (n+1)→F≃ₜF) (sa:∀ i z,AnalyticAt ℝ (S i) z)
    (E:Fin (n+1)→Edge Y) (rank:n+1<Module.finrank ℝ F)
    {ι:Type} [Countable ι] (U:ι→Submodule ℝ F) (whole:ι) (ut:U whole=⊤) (h:ι→ℝ) (hw:h whole=0) (hp:∀ i,i≠whole→0<h i)
    (t r:ℝ) (big:((n+1:ℕ):ℝ)<t) (src:∀ i,∃ x∈O,t≤rk (fderiv ℝ G x) (U i)+h i)
    (D:OriginalGraphArity.Data (n+1) C.raw C.e (frames C.L C.d C.pad) U h)
    (sd:exactLocal C.raw r) (ed:exactLocal ((C.raw.restrict (C.e ⁻¹' O)).map (G ∘ C.e)) t) (w:Fin (n+1)→ℝ≥0) (c:ℝ≥0):
    Source E (fun i=>(w i • (P i).inSpace.restrict ((S i) ⁻¹' O)).map (G ∘ (S i))) (c • (C.raw.restrict (C.e ⁻¹' O)).map (G ∘ C.e)) t:=by
  classical
  let B:=Base.combine P
  letI:MeasurableSpace (F→L[ℝ]V (n+1)):=borel _
  letI:BorelSpace (F→L[ℝ]V (n+1)):=⟨rfl⟩
  have pf:=OriginalAddressSpan.rows B.E (fun j (_:ℕ)=>B.pad j) B.span
  have cf:=OriginalAddressSpan.rows C.E (fun j (_:ℕ)=>C.pad j) C.span
  exact Source.product B.p B.positive B.L B.b B.E B.meas B.recurse B.d B.lo_pos B.d_lo B.up_nonneg B.d_up B.pad B.similar B.R_nonneg B.radius pf
    C.p C.L C.b C.E C.meas C.continuous C.recurse C.d C.pad C.similar C.up_nonneg C.d_up C.lo_pos C.d_lo C.R_nonneg C.radius C.positive cf
    C.e B.e O oO con ne G mg an S sa E rank D.dim D.joint D.hsc D.hscJ D.invariant D.invariantJ U whole ut h hw hp t r big src D.low D.attained D.attainedJ
    (fun i=>(P i).inSpace) w c (Base.combine_law P) D.grid D.gridJ sd ed
#print axioms Source.family
end ConditionalPowers.OriginalGeometricGraph
