import MovingExceptions.MinorWitness
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank

/-! From a spanning family to a nonvanishing sum of squares.
The test uses every ordered selection and makes no local choice of
a preferred minor. -/
noncomputable section
namespace MovingExceptions.Strips
open Set Module Matrix
variable {I : Type*} [Fintype I] {k : ℕ}

theorem positive_of_span (V : I → Fin k → ℝ)
    (h : Submodule.span ℝ (range V) = ⊤) : 0 < minors V := by
  classical
  obtain ⟨S,hs,he,hi⟩ := exists_linearIndependent ℝ (range V)
  letI := (finite_range V).subset hs |>.fintype
  have ht : Submodule.span ℝ (range (fun x : S => x.val)) = ⊤ := by
    simpa [Subtype.range_coe] using he.trans h
  have hcard : Fintype.card S = k := by
    rw [← finrank_span_eq_card hi]
    rw [ht,finrank_top]
    simp
  let e := (Fintype.equivFinOfCardEq hcard).symm
  choose a ha using fun i => hs (e i).property
  have hi' : LinearIndependent ℝ (block V a).col := by
    have hcol : (block V a).col = fun j => (e j).val := by
      funext j
      exact ha j
    rw [hcol]
    exact hi.comp e e.injective
  have hdet : (block V a).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_cols_iff_isUnit.mp hi')).ne_zero
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨a,Finset.mem_univ _,sq_pos_of_ne_zero hdet⟩

theorem analytic_minors {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {V : W → I → Fin k → ℝ} {w : W}
    (h : ∀ i a, AnalyticAt ℝ (fun t => V t i a) w) :
    AnalyticAt ℝ (fun t => minors (V t)) w := by
  unfold minors
  apply Finset.analyticAt_fun_sum
  intro a _
  apply AnalyticAt.pow
  simp only [Matrix.det_apply']
  apply Finset.analyticAt_fun_sum
  intro σ _
  refine analyticAt_const.mul ?_
  apply Finset.analyticAt_fun_prod
  exact fun _ _ => h _ _

end MovingExceptions.Strips
