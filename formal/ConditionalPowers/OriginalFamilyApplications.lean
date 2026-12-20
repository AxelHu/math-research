import ConditionalPowers.OriginalFamilyPlanes
import ConditionalPowers.OriginalFamilyGraphSet
import ConditionalPowers.OriginalExceptionalBudget
import ConditionalPowers.OriginalHausdorffProjection
import Mathlib.Tactic
noncomputable section
open Set Function MeasureTheory Filter Topology
open scoped NNReal ENNReal
namespace ConditionalPowers.OriginalFamilyApplications
open OriginalSourceFamilies OriginalCountablePlanes OriginalPlaneSetPassage
variable {F Y:Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y] [StandardBorelSpace Y] [HasBesicovitchCovering Y]
/-- The same exceptional family shows the individual Schubert bound, the sharper Borel remainder and the total rounded estimate. -/
def Total (k m r:ℕ) (t:ℝ) (p:Submodule ℝ Y→Prop):Prop:=
  ∃ (B:Set (Submodule ℝ Y×ℕ)) (R:Set (Y→L[ℝ]Y)),B.Countable ∧ MeasurableSet R ∧
    dimH R≤((k*(m-k)-(r-k):ℕ):ℝ≥0∞) ∧
    (∀ w∈B,dimH (OriginalGlobalSchubert.variety k w.1 w.2)≤((k*(m-k)-(⌈t⌉₊-k):ℕ):ℝ≥0∞)) ∧
    dimH (Bad k B∪R)≤((k*(m-k)-(⌈t⌉₊-k):ℕ):ℝ≥0∞) ∧
    ∀ K:Submodule ℝ Y,Module.finrank ℝ K=k → K.starProjection∉Bad k B∪R → p K
variable [MeasurableSpace (Y→L[ℝ]Y)] [BorelSpace (Y→L[ℝ]Y)]
/-- Both original set applications from *one and the same* cited compact-return input. There is no projection/slicing or star law, exceptional-set hypothesis, per-approximant generic rank or Frostman input. -/
theorem both {k m a n j:ℕ} (hk:0<k) (basis:Module.Basis (Fin m) ℝ Y)
    {f:(Fin a→Y)→(Fin n→Y)→Fin j→ℝ} (order:OriginalOrderedEdges.Order a k f)
    (M:ℕ→Member F) {O:Set F} (ou:IsOpen O) (conn:IsPreconnected O) (ne:O.Nonempty)
    {G:F→Y} (mg:Measurable G) (an:AnalyticOnNhd ℝ G O) [∀ l,IsProbabilityMeasure ((M l).law O G)]
    (S:Set Y) (t:ℝ) (dimS:dimH S=ENNReal.ofReal t) (C:ℕ→Set Y) (cp:∀ l,IsCompact (C l)) (sub:∀ l,C l⊆S)
    (car:∀ l,∀ᵐ x ∂(M l).law O G,x∈C l) (d:ℕ→ℝ) (lim:Tendsto d atTop (𝓝 t))
    (big:(k:ℝ)<t) (parts:ℕ→Set Y) (inc:S⊆⋃ l,parts l) (cover:∀ l,BoxProducts.coversAtMost (parts l) ⟨t,(Nat.cast_nonneg k).trans big.le⟩)
    (data:∀ l,SectionData (M l) O G k (d l)):
    let P:={p∈OriginalGraphSetPass.tuples a S|Injective p ∧ OriginalGraphSetPass.SetLaw S t (f p)}
    Total k m (OriginalGenericRank.value G O) t (SetLaw S (ENNReal.ofReal (t-k))) ∧
      dimH P=ENNReal.ofReal (a*t) ∧ P.Nonempty:=by
  refine ⟨?_,OriginalFamilyGraphSet.fromLimit order M ou conn ne mg an S t C cp sub car d lim big ((Nat.cast_nonneg k).trans big.le) parts inc cover data⟩
  have upper (l:ℕ):d l≤(OriginalGenericRank.value G O:ℝ):=by
    let B:=M l
    let H:=G ∘ B.move
    have hn:(B.move ⁻¹' O).Nonempty:=ne.preimage' (fun y _=>B.move.surjective y)
    obtain ⟨z,hz,eq⟩:=(data l).test (data l).whole
    rw [(data l).zero,add_zero] at eq
    have rk:OriginalChartStrictness.rk (fderiv ℝ H z) ((data l).U (data l).whole)≤OriginalGenericRank.value G O:=
      (OriginalSourceCoordinateRank.restricted _ _).trans (((OriginalGenericRank.data H hn).1 z hz).trans_eq (OriginalGenericRank.unchanged B.move B.forward B.backward an))
    exact eq.trans (by exact_mod_cast rk)
  have limit:t≤(OriginalGenericRank.value G O:ℝ):=le_of_tendsto lim (Eventually.of_forall upper)
  unfold Total
  apply OriginalExceptionalBudget.total (Z:=Y) (b:=k*(m-k)) (Nat.sub_le_sub_right (Nat.ceil_le.mpr limit) k) (SetLaw S (ENNReal.ofReal (t-k)))
  exact OriginalHausdorffProjection.set S t dimS big (fun l=>(M l).law O G) C cp sub car d lim
    (fun l hl=>OriginalFamilyPlanes.member hk basis (M l) ou conn ne mg an hl (data l))
#print axioms both
end ConditionalPowers.OriginalFamilyApplications
