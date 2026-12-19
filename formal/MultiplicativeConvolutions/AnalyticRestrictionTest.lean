import MultiplicativeConvolutions.RestrictionMinors
import MultiplicativeConvolutions.SeparatedAnalyticTests
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! A single nonnegative polynomial (the sum of all squared minors of the
prescribed order) detects loss of rank and gives a single separated analytic
test on every parameter compactum. -/
noncomputable section
namespace MultiplicativeConvolutions.AnalyticRestrictionTest
open Set Finset Matrix Module
open scoped BigOperators Classical Matrix
open MultiplicativeConvolutions.RestrictionMinors
open MultiplicativeConvolutions.SeparatedAnalyticTests
variable {I J : Type*} [Fintype I] [Fintype J]

abbrev IJ (I J : Type*) (l : ℕ) := (Fin (l+1)→J)×(Fin (l+1)→I)
def detAt (l : ℕ) (D : J→I→ℝ) (f : IJ I J l) :=
  ((Matrix.of D).submatrix f.1 f.2).det
def test (l : ℕ) (D : J→I→ℝ) := ∑ f : IJ I J l,(detAt l D f)^2

theorem test_zero_iff (l : ℕ) (D : J→I→ℝ) : test l D=0 ↔ (Matrix.of D).rank≤l := by
  rw [rank_le_iff_minors_zero]
  constructor
  · intro h u v
    have H := Finset.single_le_sum (fun j (_ : j∈Finset.univ)=>sq_nonneg (detAt l D j)) (Finset.mem_univ (u,v))
    rw [←test,h] at H
    change (detAt l D (u,v))=0
    nlinarith [sq_nonneg (detAt l D (u,v))]
  · intro h
    apply Finset.sum_eq_zero
    intro f _
    simp only [detAt,h,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow]

theorem test_smooth (l : ℕ) : ContDiff ℝ 1 (test (I:=I) (J:=J) l) := by
  unfold test detAt
  simp only [Matrix.det_apply',Matrix.submatrix_apply,Matrix.of_apply]
  fun_prop

set_option maxHeartbeats 750000 in
theorem test_lipschitz_ball (l : ℕ) (R : ℝ) :
    ∃ L : ℝ,0≤L ∧ ∀ D D' : J→I→ℝ,‖D‖≤R → ‖D'‖≤R →
       |test l D-test l D'|≤L*‖D-D'‖ := by
  obtain ⟨L,hL⟩ := (test_smooth (I:=I) (J:=J) l).contDiffOn.exists_lipschitzOnWith
    (by decide) (convex_closedBall (0 : J→I→ℝ) R) (isCompact_closedBall _ _)
  refine ⟨L,L.coe_nonneg,fun D D' hD hD'=>?_⟩
  have hh := hL.dist_le_mul D (by simpa using hD : D∈Metric.closedBall 0 R) D' (by simpa using hD' : D'∈Metric.closedBall 0 R)
  exact hh

variable {P X : Type*} [TopologicalSpace P] [NormedAddCommGroup X] [NormedSpace ℝ X]
theorem separated_test (Ω : Set X) (l : ℕ) (D : P→X→J→I→ℝ)
    (hD : ∀ i j,Sep Ω (fun p x=>D p x i j)) :
    Sep Ω (fun p x=>test l (D p x)) := by
  unfold test
  apply sums
  intro f _
  rw [show (fun p x=>detAt l (D p x) f ^ 2)=(fun p x=>detAt l (D p x) f*detAt l (D p x) f) by funext p x;ring]
  suffices H : Sep Ω (fun p x=>detAt l (D p x) f) from times Ω H H
  simp only [detAt,Matrix.det_apply',Matrix.submatrix_apply,Matrix.of_apply]
  apply sums
  intro σ _
  apply times Ω (constTest Ω _)
  exact prods Ω Finset.univ _ (fun i _=>hD _ _)

theorem separated_restriction (Ω : Set X) (l : ℕ) (D : X→J→I→ℝ) (Q : P→I→I→ℝ)
    (hD : ∀ i j,AnalyticOnNhd ℝ (fun x=>D x i j) Ω) (hQ : ∀ i j,Continuous (fun p=>Q p i j)) :
    Sep Ω (fun p x=>test l ((Matrix.of (D x))*(Matrix.of (Q p)))) := by
  apply separated_test
  intro i j
  simp only [Matrix.mul_apply,Matrix.of_apply]
  apply sums
  intro k _
  exact times Ω (of_analytic Ω _ (hD i k)) (of_continuous Ω _ (hQ k j))

end MultiplicativeConvolutions.AnalyticRestrictionTest
