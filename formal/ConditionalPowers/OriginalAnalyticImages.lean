import ConditionalPowers.OriginalDomainExtension
import ConditionalPowers.OriginalBareApplications
import Mathlib.Tactic
noncomputable section
open Set Function MeasureTheory Filter Topology
open scoped NNReal ENNReal
namespace ConditionalPowers.OriginalAnalyticImages
open OriginalSourceFamilies OriginalCountablePlanes OriginalPlaneSetPassage OriginalReturnCarrier OriginalBareSource OriginalBareApplications OriginalDomainExtension
variable {F Y:Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y] [StandardBorelSpace Y] [HasBesicovitchCovering Y]
variable [MeasurableSpace (Y→L[ℝ]Y)] [BorelSpace (Y→L[ℝ]Y)]
/-- Original set is exactly the image of the original source inside the analytic domain. No measurability, analyticity or chosen values are required outside that domain. -/
theorem sets {k m a n j:ℕ} (hk:0<k) (basis:Module.Basis (Fin m) ℝ Y)
    {f:(Fin a→Y)→(Fin n→Y)→Fin j→ℝ} (order:OriginalOrderedEdges.Order a k f)
    (R:ℕ→Return F) {O:Set F} (ou:IsOpen O) (conn:IsPreconnected O) (ne:O.Nonempty)
    {G:F→Y} (an:AnalyticOnNhd ℝ G O)
    (X:Set F) (inside:∀ l z,placed (R l).member z∈X∩O)
    (d:ℕ→ℝ) {t:ℝ} (lim:Tendsto d atTop (𝓝 t))
    (big:(k:ℝ)<t) (parts:ℕ→Set Y) (inc:G '' (X∩O)⊆⋃ l,parts l) (box:∀ l,BoxProducts.coversAtMost (parts l) ⟨t,(Nat.cast_nonneg k).trans big.le⟩)
    (data:∀ l,SectionData (unit (R l).member) O (OriginalDomainExtension.extend O G) k (d l)):
    let S:=G '' (X∩O)
    let P:={p∈OriginalGraphSetPass.tuples a S|Injective p ∧ OriginalGraphSetPass.SetLaw S t (f p)}
    (∀ n:ℕ,dimH (OriginalGraphSetPass.tuples n S)=ENNReal.ofReal (n*t)) ∧
    OriginalFamilyApplications.Total k m (OriginalGenericRank.value G O) t (SetLaw S (ENNReal.ofReal (t-k))) ∧
      dimH P=ENNReal.ofReal (a*t) ∧ P.Nonempty:=by
  have holds:=OriginalBareApplications.sets hk basis order R ou conn ne (OriginalDomainExtension.measurable ou an) (OriginalDomainExtension.analytic ou an) (G '' (X∩O)) (fun l z=>(inside l z).2) (fun l z=>⟨placed (R l).member z,inside l z,(OriginalDomainExtension.eq_on G (inside l z).2).symm⟩) d lim big parts inc box data
  simpa only [OriginalDomainExtension.rank ou G] using holds
omit [MeasurableSpace (Y→L[ℝ]Y)] [BorelSpace (Y→L[ℝ]Y)] in
theorem measure (B:Bare F) {O:Set F} (ou:IsOpen O) (conn:IsPreconnected O)
    (hit:∃ z,B.base.e (RealStopGeometry.eval B.base.E z)∈O) {G:F→Y} (an:AnalyticOnNhd ℝ G O)
    {k a n j:ℕ} {f:(Fin a→Y)→(Fin n→Y)→Fin j→ℝ} (order:OriginalOrderedEdges.Order a k f)
    {t:ℝ} (big:(k:ℝ)<t) (D:SectionData (OriginalBareApplications.Bare.originalMember B) O (OriginalDomainExtension.extend O G) k t):
    let ρ:=((B.base.raw.restrict (B.base.e ⁻¹' O)).map (G ∘ B.base.e))
    ∀ᵐ p ∂OriginalGraphFiniteStep.config ρ a,(OriginalGraphFiniteStep.config ρ n).map (f p)≪volume ∧
      ∀ᵐ y ∂(OriginalGraphFiniteStep.config ρ n).map (f p),FibreMeasure.exactLocal (ProbabilityTheory.condDistrib id (f p) (OriginalGraphFiniteStep.config ρ n) y) (n*t-j):=by
  have H:=OriginalBareApplications.measure B ou conn hit (OriginalDomainExtension.measurable ou an) (OriginalDomainExtension.analytic ou an) order big D
  have eq:(B.base.raw.restrict (B.base.e ⁻¹' O)).map ((OriginalDomainExtension.extend O G) ∘ B.base.e)=(B.base.raw.restrict (B.base.e ⁻¹' O)).map (G ∘ B.base.e):=by
    apply Measure.map_congr
    filter_upwards [ae_restrict_mem (μ:=B.base.raw) (ou.preimage B.base.e.continuous).measurableSet] with x hx using OriginalDomainExtension.eq_on G hx
  simpa only [eq] using H
#print axioms measure
#print axioms sets
end ConditionalPowers.OriginalAnalyticImages
