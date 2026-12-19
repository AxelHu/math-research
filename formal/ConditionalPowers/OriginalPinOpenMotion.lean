import ConditionalPowers.OriginalStarPatchMotion
import ConditionalPowers.OriginalRankNeighborhood
import ConditionalPowers.OriginalMovingProjection
import Mathlib.Tactic
noncomputable section
open MeasureTheory Set Filter Function
open scoped Topology
namespace ConditionalPowers.OriginalPinOpenMotion
open OriginalStarMotion OriginalStarRows
variable {X E Z:Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace Z]
local instance completeE:CompleteSpace E:=FiniteDimensional.complete ℝ E
local instance completeK {s:ℕ} (P:E→L[ℝ]V s):CompleteSpace P.ker:=P.isClosed_ker.isComplete.completeSpace_coe
/-- Openness of surjectivity in the true Euclidean row space. -/
theorem onto {s:ℕ} (P:Z→E→L[ℝ]V s) (a:Z) (cont:ContinuousAt P a) (h:Surjective (P a)):
    ∀ᶠ z in 𝓝 a,Surjective (P z):=by
  have ev:=cont.tendsto.eventually (OriginalRankNeighborhood.lower (P a))
  filter_upwards [ev] with z hz
  rw [LinearMap.range_eq_top.mpr h,finrank_top] at hz
  exact LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) hz))
/-- A derivative row outside the row space stays outside on nearby surjective matrices: project its original witness into the moving true kernel. -/
theorem outside {s:ℕ} (P:Z→E→L[ℝ]V s) (L:Z→E→L[ℝ]ℝ) (a:Z)
    (cont:ContinuousAt P a) (cl:ContinuousAt L a) (h:Surjective (P a)) (outside':(L a).toLinearMap∉(P a).toLinearMap.dualMap.range):
    ∀ᶠ z in 𝓝 a,(L z).toLinearMap∉(P z).toLinearMap.dualMap.range:=by
  rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker,Submodule.mem_dualAnnihilator] at outside'
  push Not at outside'
  obtain ⟨w,hw,ne⟩:=outside'
  let v:=fun z=>OriginalMovingProjection.formula (P z) w
  have cv:ContinuousAt v a:=((OriginalMovingProjection.continuousAt_formula (P a) h).comp cont).clm_apply continuousAt_const
  have at0:v a=w:=by
    change OriginalMovingProjection.formula (P a) w=w
    rw [OriginalMovingProjection.eq_projection _ h]
    exact (P a).ker.starProjection_eq_self_iff.mpr hw
  have nonzero:L a (v a)≠0:=by rw [at0];exact ne
  filter_upwards [onto P a cont h,(cl.clm_apply cv).eventually_ne nonzero] with z hz hn
  rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker,Submodule.mem_dualAnnihilator]
  intro vanish
  apply hn
  apply vanish (v z)
  dsimp [v]
  rw [OriginalMovingProjection.eq_projection _ hz]
  exact ((P z).ker.orthogonalProjection w).property
/-- For a genuine star a single pin changes only its own row as an identity throughout the joint patch. It suffices that the outside directions exist only at its centre. -/
theorem patch {s:ℕ} (P:Z→E→L[ℝ]V s) (D:Z→(Fin s→X)→L[ℝ](E→L[ℝ]V s)) (a:Z)
    (cp:ContinuousAt P a) (cd:ContinuousAt D a) (sur:Surjective (P a))
    (structural:∀ᶠ z in 𝓝 a,∀ i j:Fin s,∀ u:Fin s→X,
      row (D z (Pi.single i (u i))) j=if j=i then row (D z u) j else 0)
    (motion:∀ i:Fin s,∃ u:Fin s→X,row (D a u) i∉(P a).toLinearMap.dualMap.range):
    ∀ᶠ z in 𝓝 a,Surjective (P z) ∧ ∀ i:Fin s,∃ u:Fin s→X,row (D z u) i∉(P z).toLinearMap.dualMap.range ∧ ∀ j:Fin s,j≠i → row (D z u) j=0:=by
  classical
  choose v hv using motion
  have each (i:Fin s):∀ᶠ z in 𝓝 a,row (D z (v i)) i∉(P z).toLinearMap.dualMap.range:=by
    let L:=fun z=>(EuclideanSpace.proj i).comp (D z (v i))
    have cL:ContinuousAt L a:=continuousAt_const.clm_comp (cd.clm_apply continuousAt_const)
    exact outside P L a cp cL sur (hv i)
  filter_upwards [onto P a cp sur,structural,eventually_all.mpr each] with z sur' st ex
  refine ⟨sur',fun i=>⟨Pi.single i (v i i),?_,?_⟩⟩
  · simpa only [st i i (v i),if_pos rfl] using ex i
  · intro j neq;rw [st i j (v i),if_neg neq]
#print axioms onto
#print axioms outside
#print axioms patch
end ConditionalPowers.OriginalPinOpenMotion
