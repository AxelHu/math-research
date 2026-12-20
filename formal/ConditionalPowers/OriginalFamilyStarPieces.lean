import ConditionalPowers.OriginalPhysicalLengthStar
import ConditionalPowers.OriginalSectionMembers
import Mathlib.Tactic
noncomputable section
open Set Function MeasureTheory ProbabilityTheory Real Metric
open scoped ENNReal NNReal
namespace ConditionalPowers.OriginalFamilyStarPieces
open OriginalSourceFamilies OriginalGraphArity OriginalMixedStarEdges OriginalChartStrictness FibreMeasure
open BernoulliPrepend TransferStops RealStopGeometry NormalizedWordOperator FirstGoodCylinders PhysicalBandDensity PhysicalSimilarityCriterion QuantifiedCylinders
variable {F Y:Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y] [HasBesicovitchCovering Y]
set_option maxHeartbeats 3000000 in
/-- The original nonsquared star has piecewise regular density from actual central cylinders, for the genuine pin product. Arbitrary different pin and central self-similar systems are permitted. Only the upstream ordinary/joint linear labels enter, including the joint lower half of the minimum formula needed to change output coordinates. -/
theorem pieces {v K:ℕ} (P:Fin (v+1)→Member F) (C:Member F) {O:Set F} (ou:IsOpen O) (conn:IsPreconnected O) (ne:O.Nonempty)
    {G:F→Y} (mg:Measurable G) (an:AnalyticOnNhd ℝ G O) (edge:Fin (v+1)→Edge Y)
    {t:ℝ} (D:SectionData C O G K t) (large:((v+1:ℕ):ℝ)<t)
    (A:Data (v+1) C.base.raw C.base.e (frames C.base.L C.base.d C.base.pad) D.U D.h)
    (jointLow:∀ M i,A.joint (M.comp C.base.e.toContinuousLinearMap)≤rk M (D.U i)+D.h i):
    let E:=RealStopGeometry.eval C.base.E
    let μ:=C.weight • C.raw O G
    ∀ᵐ u ∂Measure.pi (fun i=>(P i).law O G),let g:=OriginalLengthStarJet.output edge u
      μ.map g≪volume ∧ (∃ Z:Set (Rect C.base.A),
        μ.map g=Measure.sum (fun w:{w:Sync C.base.A // First Z w}=>C.weight • (((addressLaw C.base.p).restrict (fibre w.val)).map (fun z=>g (G (C.move (C.base.e (E z))))))) ∧
        ∀ w:{w:Sync C.base.A // First Z w},Regular (C.weight • (((addressLaw C.base.p).restrict (fibre w.val)).map (fun z=>g (G (C.move (C.base.e (E z)))))))) ∧
      ∀ᵐ y ∂μ.map g,exactLocal (condDistrib id g μ y) (t-(v+1:ℕ)):=by
  classical
  let B:=Base.combine (fun i=>(P i).base)
  let S:=fun i=>Member.relative (P i) C
  let U:=C.move ⁻¹' O
  let H:=G ∘ C.move
  letI:MeasurableSpace (F→L[ℝ]EuclideanSpace ℝ (Fin (v+1))):=borel _
  letI:BorelSpace (F→L[ℝ]EuclideanSpace ℝ (Fin (v+1))):=⟨rfl⟩
  have openU:IsOpen U:=ou.preimage C.move.continuous
  have connected:IsPreconnected U:=C.move.isPreconnected_preimage.mpr conn
  have analytic:AnalyticOnNhd ℝ H U:=fun z hz=>(an _ hz).comp (C.forward z)
  have rank:v+1<Module.finrank ℝ F:=by
    obtain ⟨z,_,b⟩:=D.test D.whole;rw [D.zero,add_zero] at b
    have up:rk (fderiv ℝ H z) (D.U D.whole)≤Module.finrank ℝ F:=(LinearMap.finrank_range_le _).trans (Submodule.finrank_le _)
    have bd:((v+1:ℕ):ℝ)<(Module.finrank ℝ F:ℝ):=large.trans_le (b.trans (by exact_mod_cast up))
    exact_mod_cast bd
  have full:=OriginalAddressSpan.rows B.E (fun i (_:ℕ)=>B.pad i) B.span
  have got:=OriginalPhysicalLengthStar.pieces B.p B.positive B.L B.b B.E B.meas B.recurse B.d B.lo_pos B.d_lo B.up_nonneg B.d_up B.pad B.similar B.R_nonneg B.radius full
    C.base.p C.base.L C.base.b C.base.E C.base.meas C.base.continuous C.base.recurse C.base.d C.base.pad C.base.similar C.base.up_nonneg C.base.d_up C.base.lo_pos C.base.d_lo C.base.R_nonneg C.base.radius C.base.e B.e U openU connected (ne.preimage' (fun y _=>C.move.surjective y)) H (mg.comp C.move.measurable) analytic S (fun i=>Member.analytic_relative _ _) edge rank A.dim A.joint A.hsc A.hscJ A.invariant A.invariantJ D.U D.whole D.whole_top D.h D.zero D.pos t D.r large D.test A.low A.attained jointLow A.attainedJ (fun i=>(P i).base.inSpace) (fun i x r _=>(P i).base.scalar _ isOpen_ball (convex_ball x r).isPreconnected) (fun i=>(P i).weight) C.weight
    (Base.combine_law (fun i=>(P i).base)) (C.base.scalar U openU connected) A.grid A.gridJ D.source D.observed
  simpa only [S,U,H,Member.pin_eq,Member.raw,comp_apply] using got
#print axioms pieces
end ConditionalPowers.OriginalFamilyStarPieces
