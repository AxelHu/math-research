import ConditionalPowers.OriginalFamilyApplications
import ConditionalPowers.OriginalReturnDimensions
import ConditionalPowers.OriginalReturnCarrier
import Mathlib.Tactic
noncomputable section
open Set Function MeasureTheory Filter Topology
open scoped NNReal ENNReal
namespace ConditionalPowers.OriginalReturnApplications
open OriginalSourceFamilies OriginalCountablePlanes OriginalPlaneSetPassage OriginalReturnCarrier
variable {F Y:Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y] [StandardBorelSpace Y] [HasBesicovitchCovering Y]
variable [MeasurableSpace (Y→L[ℝ]Y)] [BorelSpace (Y→L[ℝ]Y)]
/-- Only actual return images and the two upstream dimension statements remain: Section 2 for each centre and Section 7 compact return construction/box cover for the set. From these one obtains both exceptional plane bounds, distinct good pins, and exact dimensions of all Cartesian powers simultaneously. -/
theorem original {k m a n j:ℕ} (hk:0<k) (basis:Module.Basis (Fin m) ℝ Y)
    {f:(Fin a→Y)→(Fin n→Y)→Fin j→ℝ} (order:OriginalOrderedEdges.Order a k f)
    (M:ℕ→Member F) {O:Set F} (ou:IsOpen O) (conn:IsPreconnected O) (ne:O.Nonempty)
    {G:F→Y} (mg:Measurable G) (an:AnalyticOnNhd ℝ G O)
    (S:Set Y) (inside:∀ l z,placed (M l) z∈O) (belongs:∀ l z,G (placed (M l) z)∈S)
    (d:ℕ→ℝ) {t:ℝ} (lim:Tendsto d atTop (𝓝 t))
    (big:(k:ℝ)<t) (parts:ℕ→Set Y) (inc:S⊆⋃ l,parts l) (box:∀ l,BoxProducts.coversAtMost (parts l) ⟨t,(Nat.cast_nonneg k).trans big.le⟩)
    (data:∀ l,SectionData (unit (M l)) O G k (d l)):
    let P:={p∈OriginalGraphSetPass.tuples a S|Injective p ∧ OriginalGraphSetPass.SetLaw S t (f p)}
    (∀ n:ℕ,dimH (OriginalGraphSetPass.tuples n S)=ENNReal.ofReal (n*t)) ∧
    OriginalFamilyApplications.Total k m (OriginalGenericRank.value G O) t (SetLaw S (ENNReal.ofReal (t-k))) ∧
      dimH P=ENNReal.ofReal (a*t) ∧ P.Nonempty:=by
  let C:=fun l=>range (G ∘ placed (M l))
  let μ:=fun l=>(unit (M l)).law O G
  have h l:=actual (M l) ou mg an (inside l)
  letI:∀ l,IsProbabilityMeasure (μ l):=fun l=>(h l).2.1
  have car l:∀ᵐ x ∂μ l,x∈C l:=(h l).2.2
  have sub l:C l⊆S:=by rintro _ ⟨z,rfl⟩;exact belongs l z
  have all l:∀ᵐ x ∂μ l,x∈S:=(car l).mono (fun _ hz=>sub l hz)
  have ed l:FibreMeasure.exactLocal (μ l) (d l):=by
    change FibreMeasure.exactLocal ((unit (M l)).law O G) _
    rw [(unit (M l)).law_eq ou mg]
    change FibreMeasure.exactLocal ((1:ℝ≥0∞) • (unit (M l)).raw O G) _
    rw [one_smul];exact (data l).observed
  let nt:0≤t:=(Nat.cast_nonneg k).trans big.le
  refine ⟨OriginalReturnDimensions.powers S nt parts inc box μ all d lim ed,?_⟩
  exact OriginalFamilyApplications.both hk basis order (fun l=>unit (M l)) ou conn ne mg an S t (OriginalReturnDimensions.original S nt parts inc box μ all d lim ed) C (fun l=>(h l).1) sub car d lim big parts inc box data
#print axioms original
end ConditionalPowers.OriginalReturnApplications
