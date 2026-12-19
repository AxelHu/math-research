import ConditionalPowers.RetainedCopies
import ConditionalPowers.StoppedActiveCells
import Mathlib.Tactic
noncomputable section
open Set Finset MeasureTheory Metric Real
open scoped Classical ENNReal
namespace ConditionalPowers.OriginalActiveBall
open NormalizedCopies PowerExpansion RetainedCopies DyadicEnergy
variable {U V:Type*} [Fintype U] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
omit [Fintype U] in
/-- The true unnormalized power on an active subtype is the sum of the
original masses over an injectively labeled event in the full terminal
tuple space. No cardinality/normalization factor is charged. -/
theorem event (S:Finset U) (p:U→ℝ) (hp:∀ u,0≤p u) (Z:U→V) (q:ℕ) (hq:0<q) (r:ℝ) (hr:0≤r) (y:V):
    let keep:=fun u:S=>p u.val
    let atom:=atomic (fun w:Fin q→S=>ENNReal.ofReal (powerWeight keep w)) (powerPosition (fun u:S=>Z u.val))
    ∃ E:Finset (Fin q→U),
      (∀ w∈E,(∀ j,w j∈S) ∧ dist ((sqrt (q:ℝ))⁻¹ • y) (normalizedPosition (fun _=>Z) w)≤r) ∧
      atom (closedBall y r)=ENNReal.ofReal (∑ w∈E,∏ j,p (w j)) := by
  classical
  intro keep atom
  let P:=powerPosition (fun u:S=>Z u.val) (n:=q)
  let B:=univ.filter (fun w:Fin q→S=>P w∈closedBall y r)
  let f:=fun w:Fin q→S=>(fun j=>(w j).val)
  let E:=B.image f
  have hf:Function.Injective f:=by intro x y h;funext j;exact Subtype.ext (congrFun h j)
  have hQ:(sqrt (q:ℝ))⁻¹≤1:=inv_le_one_of_one_le₀ (one_le_sqrt.mpr (by exact_mod_cast hq))
  refine ⟨E,?_,?_⟩
  · intro w h
    obtain ⟨v,hv,rfl⟩:=mem_image.mp h
    refine ⟨fun j=>(v j).property,?_⟩
    have hit:dist (P v) y≤r:=(mem_filter.mp hv).2
    have norm:dist (normalizedPosition (fun (_:Fin q) u=>Z u.val) v) ((sqrt (q:ℝ))⁻¹ • y)≤(sqrt (q:ℝ))⁻¹*r:=
      (normalized_ball_rescale (fun u:S=>Z u.val) q hq v y r).mp hit
    rw [dist_comm];exact norm.trans ((mul_le_mul_of_nonneg_right hQ hr).trans_eq (one_mul r))
  · rw [show atom (closedBall y r)=∑ w∈B,ENNReal.ofReal (powerWeight keep w) from
      atomic_apply_finset_label _ _ _ isClosed_closedBall.measurableSet]
    rw [show (∑ w∈E,∏ j,p (w j))=∑ v∈B,∏ j,p ((f v) j) from sum_image hf.injOn]
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _=>prod_nonneg (fun _ _=>hp _))]
    rfl
#print axioms event
end ConditionalPowers.OriginalActiveBall
