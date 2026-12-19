import MultiplicativeConvolutions.SeparableDifferential
import MultiplicativeConvolutions.QuotientNullLift
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! Quotienting by the span of a cut removes exactly those columns from the separated analytic readout; the actual orthogonal quotient is used for Lebesgue nullity. -/
noncomputable section
namespace MultiplicativeConvolutions.SeparableCutQuotient
open Set MeasureTheory Module Topology Matrix
open scoped NNReal
open MultiplicativeConvolutions.SeparableDifferential MultiplicativeConvolutions.CutFromPerturbations
open MultiplicativeConvolutions.WeightedCriterion MultiplicativeConvolutions.EuclideanKernelProjection
open MultiplicativeConvolutions.CoordinateBallEnergy
variable {I : Type*} [Fintype I] [DecidableEq I] {q : ℕ}
def spanA (A : Matrix (Fin q) I ℝ) (S : Finset I):=Submodule.span ℝ (column A '' (S:Set I))
def quotient (A : Matrix (Fin q) I ℝ) (S : Finset I):=(spanA A S)ᗮ.orthogonalProjection
def survivor (A : Matrix (Fin q) I ℝ) (S : Finset I) (φ : I→ℝ→ℝ) (y : ↥(Sᶜ)→ℝ) : (spanA A S)ᗮ:=
  ∑ i : ↥(Sᶜ),φ i.val (y i) • quotient A S (column A i.val)
omit [Fintype I] [DecidableEq I] in
theorem onto (A : Matrix (Fin q) I ℝ) (S : Finset I) : Function.Surjective (quotient A S):=by
  intro y
  refine ⟨y.val,?_⟩
  exact Submodule.orthogonalProjection_mem_subspace_eq_self y
omit [Fintype I] [DecidableEq I] in
theorem dimension (A : Matrix (Fin q) I ℝ) (S : Finset I) :
    cutRank (column A) S+finrank ℝ (spanA A S)ᗮ=q:=by
  simpa only [finrank_euclideanSpace,Fintype.card_fin] using (spanA A S).finrank_add_finrank_orthogonal
omit [DecidableEq I] in
theorem as_columns (A : Matrix (Fin q) I ℝ) (φ : I→ℝ→ℝ) (x : I→ℝ) :
    eucl (separated A φ x)=∑ i,φ i (x i) • column A i:=by
  apply coords.injective
  rw [map_sum]
  simp_rw [map_smul]
  funext k
  change (∑ i,A k i*φ i (x i))=(∑ i,φ i (x i) • A.col i) k
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl (fun i _=>mul_comm ..)
theorem factor (A : Matrix (Fin q) I ℝ) (S : Finset I) (φ : I→ℝ→ℝ) (x : I→ℝ) :
    quotient A S (eucl (separated A φ x))=survivor A S φ (fun i=>x i.val):=by
  rw [as_columns,map_sum]
  simp_rw [map_smul]
  let f (i : I):=φ i (x i) • quotient A S (column A i)
  change (∑ i,f i)=∑ i : ↥(Sᶜ),f i.val
  rw [←Finset.sum_add_sum_compl S f]
  have hzero : ∑ i∈S,f i=0:=Finset.sum_eq_zero (fun i hi=>by
    have hi' : column A i∈spanA A S:=Submodule.subset_span ⟨i,hi,rfl⟩
    simp only [f,quotient,Submodule.orthogonalProjection_orthogonal_apply_eq_zero hi',smul_zero])
  rw [hzero,zero_add]
  exact (Finset.sum_attach Sᶜ f).symm
theorem regular_survivor (A : Matrix (Fin q) I ℝ) (S : Finset I) {φ : I→ℝ→ℝ} {Ω : I→Set ℝ}
    (hf : ∀ i,AnalyticOnNhd ℝ (φ i) (Ω i)) {x : ↥(Sᶜ)→ℝ} (hx : ∀ i,x i∈Ω i.val) :
    ∃ K : ℝ≥0,∃ t∈nhds x,LipschitzOnWith K (survivor A S φ) t:=by
  have h : ContDiffAt ℝ 1 (survivor A S φ) x:=by
    apply ContDiffAt.sum
    intro i _
    have hc:= (hf i.val _ (hx i)).comp (f:=fun z : ↥(Sᶜ)→ℝ=>z i) (x:=x)
      ((ContinuousLinearMap.proj i : (↥(Sᶜ)→ℝ)→L[ℝ]ℝ).analyticAt x)
    exact (hc.contDiffAt (n:=1)).smul contDiffAt_const
  exact h.exists_lipschitzOnWith
end MultiplicativeConvolutions.SeparableCutQuotient
