import MultiplicativeConvolutions.CutFromPerturbations
import MultiplicativeConvolutions.AnalyticActualDifferential

/-! Separable analytic observations on an actual product of intervals: the transported Fréchet derivative, and its exact change under a single-coordinate perturbation. -/
noncomputable section
namespace MultiplicativeConvolutions.SeparableDifferential
open Set Matrix Module
open MultiplicativeConvolutions.WeightedCriterion MultiplicativeConvolutions.CutFromPerturbations
open MultiplicativeConvolutions.AnalyticActualDifferential MultiplicativeConvolutions.EuclideanKernelProjection
open scoped Classical
variable {I : Type*} [Fintype I] {q : ℕ}
def box (Ω : I→Set ℝ):=Set.pi univ Ω
omit [Fintype I] in
theorem mem_box {Ω : I→Set ℝ} {x} : x∈box Ω ↔ ∀ i,x i∈Ω i:=by simp [box,Set.mem_pi]
theorem open_box {Ω : I→Set ℝ} (h : ∀ i,IsOpen (Ω i)) : IsOpen (box Ω):=isOpen_set_pi (finite_univ) (fun i _=>h i)
omit [Fintype I] in
theorem connected_box {Ω : I→Set ℝ} (h : ∀ i,IsPreconnected (Ω i)) : IsPreconnected (box Ω):=isPreconnected_univ_pi h
omit [Fintype I] in
theorem nonempty_box {Ω : I→Set ℝ} (h : ∀ i,(Ω i).Nonempty) : (box Ω).Nonempty:=
  ⟨fun i=>(h i).choose,mem_box.mpr (fun i=>(h i).choose_spec)⟩
def separated (A : Matrix (Fin q) I ℝ) (φ : I→ℝ→ℝ) (x : I→ℝ) (k : Fin q):=∑ i,A k i*φ i (x i)
def column (A : Matrix (Fin q) I ℝ) (i : I) : E (Fin q):=coords.symm (A.col i)
theorem analytic {Ω : I→Set ℝ} (A : Matrix (Fin q) I ℝ) {φ : I→ℝ→ℝ} (hf : ∀ i,AnalyticOnNhd ℝ (φ i) (Ω i)) :
    AnalyticOnNhd ℝ (separated A φ) (box Ω):=by
  intro x hx
  apply analyticAt_pi_iff.mpr
  intro k
  apply Finset.analyticAt_fun_sum
  intro i _
  exact analyticAt_const.mul ((hf i _ (mem_box.mp hx i)).comp (f:=fun z : I→ℝ=>z i) (x:=x) ((ContinuousLinearMap.proj i : (I→ℝ)→L[ℝ]ℝ).analyticAt _))
theorem derivative {Ω : I→Set ℝ} (A : Matrix (Fin q) I ℝ) {φ : I→ℝ→ℝ} (hf : ∀ i,AnalyticOnNhd ℝ (φ i) (Ω i))
    {x : I→ℝ} (hx : x∈box Ω) (v : I→ℝ) (k : Fin q) :
    fderiv ℝ (separated A φ) x v k=∑ i,A k i*(deriv (φ i) (x i)*v i):=by
  let P (i : I):=(ContinuousLinearMap.proj i : (I→ℝ)→L[ℝ]ℝ)
  let D (k : Fin q):=∑ i,A k i • ((deriv (φ i) (x i)) • P i)
  have h : HasFDerivAt (separated A φ) (ContinuousLinearMap.pi D) x:=by
    apply hasFDerivAt_pi.mpr
    intro j
    exact HasFDerivAt.fun_sum (fun i (_ : i∈Finset.univ)=>(((hf i _ (mem_box.mp hx i)).differentiableAt.hasDerivAt.comp_hasFDerivAt x (P i).hasFDerivAt).const_mul (A j i)))
  rw [h.fderiv]
  change (∑ i,A k i • ((deriv (φ i) (x i)) • P i)) v=_
  rw [ContinuousLinearMap.sum_apply]
  rfl
def restricted (A : Matrix (Fin q) I ℝ) (φ : I→ℝ→ℝ) (V : Submodule ℝ (E I)) (x : I→ℝ):=
  (actual (separated A φ) x).comp V.subtypeL
theorem continuous_restricted {Ω : I→Set ℝ} (A : Matrix (Fin q) I ℝ) {φ : I→ℝ→ℝ} (hf : ∀ i,AnalyticOnNhd ℝ (φ i) (Ω i))
    (V : Submodule ℝ (E I)) : ContinuousOn (restricted A φ V) (box Ω):=
  (actual_continuousOn _ (analytic A hf)).clm_comp continuousOn_const
theorem change_one [DecidableEq I] {Ω : I→Set ℝ} (A : Matrix (Fin q) I ℝ) {φ : I→ℝ→ℝ} (hf : ∀ i,AnalyticOnNhd ℝ (φ i) (Ω i))
    (V : Submodule ℝ (E I)) {x : I→ℝ} (hx : x∈box Ω) (j : I) {z : ℝ} (hz : Function.update x j z∈box Ω) (v : V) :
    restricted A φ V (Function.update x j z) v=restricted A φ V x v+
      ((deriv (φ j) z-deriv (φ j) (x j))*atCoord V j v) • column A j:=by
  apply coords.injective
  rw [map_add,map_smul]
  funext k
  change fderiv ℝ (separated A φ) (Function.update x j z) (coords v.val) k =
    fderiv ℝ (separated A φ) x (coords v.val) k + ((deriv (φ j) z-deriv (φ j) (x j))*coords v.val j)*(A k j)
  rw [derivative A hf hz,derivative A hf hx,add_comm (∑ i, _) _,← sub_eq_iff_eq_add,←Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single j]
  · rw [Function.update_self];ring
  · intro i _ hij
    rw [Function.update_of_ne hij];ring
  · simp
end MultiplicativeConvolutions.SeparableDifferential
