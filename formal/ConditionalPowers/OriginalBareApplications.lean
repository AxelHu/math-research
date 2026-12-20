import ConditionalPowers.OriginalGraphSingleSource
import ConditionalPowers.OriginalBareSource
import ConditionalPowers.OriginalReturnApplications
import ConditionalPowers.OriginalReturnDimensions
import ConditionalPowers.OriginalReturnCarrier
import Mathlib.Tactic
noncomputable section
open Set Function MeasureTheory Filter Topology
open scoped NNReal ENNReal
namespace ConditionalPowers.OriginalBareApplications
open OriginalSourceFamilies OriginalCountablePlanes OriginalPlaneSetPassage OriginalReturnCarrier
open OriginalBareSource
/-- An original Section 7 system and its coordinate change. No weights for the induced output law, no code, no radius or clock bounds are supplied. -/
structure Return (F:Type) [NormedAddCommGroup F] [NormedSpace ℝ F] where
  system:Bare F
  move:F≃ₜF
  forward:∀ x,AnalyticAt ℝ move x
  backward:∀ x,AnalyticAt ℝ move.symm x
def Return.member {F:Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (R:Return F):Member F:=
  ⟨R.system.base,R.move,R.forward,R.backward,1,zero_lt_one⟩
variable {F Y:Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y] [StandardBorelSpace Y] [HasBesicovitchCovering Y]
variable [MeasurableSpace (Y→L[ℝ]Y)] [BorelSpace (Y→L[ℝ]Y)]
/-- Both original set theorems from a family of the defining similarities and translations, with no separate realization or regularity hypotheses on the output laws. -/
theorem sets {k m a n j:ℕ} (hk:0<k) (basis:Module.Basis (Fin m) ℝ Y)
    {f:(Fin a→Y)→(Fin n→Y)→Fin j→ℝ} (order:OriginalOrderedEdges.Order a k f)
    (R:ℕ→Return F) {O:Set F} (ou:IsOpen O) (conn:IsPreconnected O) (ne:O.Nonempty)
    {G:F→Y} (mg:Measurable G) (an:AnalyticOnNhd ℝ G O)
    (S:Set Y) (inside:∀ l z,placed (R l).member z∈O) (belongs:∀ l z,G (placed (R l).member z)∈S)
    (d:ℕ→ℝ) {t:ℝ} (lim:Tendsto d atTop (𝓝 t))
    (big:(k:ℝ)<t) (parts:ℕ→Set Y) (inc:S⊆⋃ l,parts l) (box:∀ l,BoxProducts.coversAtMost (parts l) ⟨t,(Nat.cast_nonneg k).trans big.le⟩)
    (data:∀ l,SectionData (unit (R l).member) O G k (d l)):
    let P:={p∈OriginalGraphSetPass.tuples a S|Injective p ∧ OriginalGraphSetPass.SetLaw S t (f p)}
    (∀ n:ℕ,dimH (OriginalGraphSetPass.tuples n S)=ENNReal.ofReal (n*t)) ∧
    OriginalFamilyApplications.Total k m (OriginalGenericRank.value G O) t (SetLaw S (ENNReal.ofReal (t-k))) ∧
      dimH P=ENNReal.ofReal (a*t) ∧ P.Nonempty:=by
  exact OriginalReturnApplications.original hk basis order (fun l=>(R l).member) ou conn ne mg an S inside belongs d lim big parts inc box data
def Bare.originalMember {F:Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (R:Bare F):Member F:=
  ⟨R.base,Homeomorph.refl F,fun _=>analyticAt_id,fun _=>analyticAt_id,1,zero_lt_one⟩
omit [MeasurableSpace (Y→L[ℝ]Y)] [BorelSpace (Y→L[ℝ]Y)] in
/-- The original, possibly unnormalised restriction of the product of canonical address laws, without supplying the coding maps, first-moment bounds or separate star data. -/
theorem measure (B:Bare F) {O:Set F} (ou:IsOpen O) (conn:IsPreconnected O)
    (hit:∃ z,B.base.e (RealStopGeometry.eval B.base.E z)∈O) {G:F→Y} (mg:Measurable G) (an:AnalyticOnNhd ℝ G O)
    {k a n j:ℕ} {f:(Fin a→Y)→(Fin n→Y)→Fin j→ℝ} (order:OriginalOrderedEdges.Order a k f)
    {t:ℝ} (big:(k:ℝ)<t) (D:SectionData (Bare.originalMember B) O G k t):
    let ρ:=((B.base.raw.restrict (B.base.e ⁻¹' O)).map (G ∘ B.base.e))
    ∀ᵐ p ∂OriginalGraphFiniteStep.config ρ a,(OriginalGraphFiniteStep.config ρ n).map (f p)≪volume ∧
      ∀ᵐ y ∂(OriginalGraphFiniteStep.config ρ n).map (f p),FibreMeasure.exactLocal (ProbabilityTheory.condDistrib id (f p) (OriginalGraphFiniteStep.config ρ n) y) (n*t-j):=by
  let C:=B.base
  exact OriginalGeometricGraph.singleSource C.p C.L C.b C.E C.meas C.continuous C.recurse C.d C.pad C.similar C.up_nonneg C.d_up C.lo_pos C.d_lo C.R_nonneg C.radius C.positive C.span C.e O ou conn hit G mg an order D.U D.whole D.whole_top D.h D.zero D.pos t D.r big D.test D.dims D.source D.observed
#print axioms measure
#print axioms sets
end ConditionalPowers.OriginalBareApplications
