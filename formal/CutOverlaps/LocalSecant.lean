import CutOverlaps.SingleStep
import Mathlib.Analysis.Calculus.MeanValue

/-! Near a diagonal point we work in an ambient ball. The
compact invariant set need not be convex or have interior. -/

noncomputable section
open Set Filter Topology Metric
open scoped NNReal
namespace CutOverlaps.Distortion

variable {𝕜 : Type*} [RCLike 𝕜] {f : 𝕜 → 𝕜} {x y : 𝕜}

theorem ball_error {C : ℝ≥0} {S : Set 𝕜} (smooth : ∀ u ∈ S, DifferentiableAt 𝕜 f u)
    (lip : LipschitzOnWith C (deriv f) S) (inside : closedBall x (dist y x) ⊆ S) :
    ‖dslope f x y - deriv f x‖ ≤ C*dist y x := by
  have base : x ∈ closedBall x (dist y x) := mem_closedBall_self (dist_nonneg : 0 ≤ dist y x)
  have top : y ∈ closedBall x (dist y x) := mem_closedBall.mpr le_rfl
  let h : 𝕜 → 𝕜 := fun u => f u - deriv f x*u
  have diff : ∀ u ∈ closedBall x (dist y x), DifferentiableAt 𝕜 h u :=
    fun u hu => (smooth u (inside hu)).sub (differentiableAt_const _ |>.mul differentiableAt_id)
  have bound : ∀ u ∈ closedBall x (dist y x), ‖deriv h u‖ ≤ C*dist y x := by
    intro u hu
    have le := lip.dist_le_mul u (inside hu) x (inside base)
    rw [dist_eq_norm] at le
    have eq : deriv h u = deriv f u - deriv f x :=
      ((smooth u (inside hu)).hasDerivAt.sub
        (by simpa using (hasDerivAt_id' u).const_mul (deriv f x) :
          HasDerivAt (fun z => deriv f x*z) (deriv f x) u)).deriv
    rw [eq]
    exact le.trans (mul_le_mul_of_nonneg_left (mem_closedBall.mp hu) C.coe_nonneg)
  have est := (convex_closedBall x (dist y x)).norm_image_sub_le_of_norm_deriv_le
    diff bound base top
  apply to_secant _ (mul_nonneg C.coe_nonneg dist_nonneg)
  rw [show f y - f x - (y-x)*deriv f x = h y - h x by unfold h; ring]
  simpa only [dist_eq_norm] using est

theorem near_diagonal (smooth : AnalyticAt 𝕜 f x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ z : 𝕜 × 𝕜 in 𝓝 (x,x),
      ‖dslope f z.1 z.2-deriv f z.1‖ ≤ C*dist z.2 z.1 ∧
      ‖deriv f z.2-deriv f z.1‖ ≤ C*dist z.2 z.1 := by
  obtain ⟨C,S,near,lip⟩ := smooth.deriv.hasStrictDerivAt.hasStrictFDerivAt.exists_lipschitzOnWith
  have here : ∀ᶠ u in 𝓝 x, DifferentiableAt 𝕜 f u :=
    smooth.eventually_analyticAt.mono fun _ h => h.differentiableAt
  obtain ⟨d,pos,sub⟩ := Metric.mem_nhds_iff.mp (inter_mem near here)
  have p : 0 < d/4 := by positivity
  refine ⟨C,C.coe_nonneg,?_⟩
  have small : ∀ᶠ z : 𝕜 × 𝕜 in 𝓝 (x,x), z.1 ∈ ball x (d/4) ∧ z.2 ∈ ball x (d/4) :=
    ((continuous_fst.tendsto (x,x)).eventually (ball_mem_nhds x p)).and
      ((continuous_snd.tendsto (x,x)).eventually (ball_mem_nhds x p))
  filter_upwards [small] with ⟨u,v⟩ huv
  have room : closedBall u (dist v u) ⊆ ball x d := by
    intro z hz
    rw [mem_ball]
    have a := mem_ball.mp huv.1
    have b := mem_ball.mp huv.2
    have c := mem_closedBall.mp hz
    linarith only [a,b,c,dist_triangle z u x,dist_triangle v x u,dist_comm u x,pos]
  have inj : ball x d ⊆ S := sub.trans inter_subset_left
  refine ⟨ball_error (fun z hz => (sub hz).2) (lip.mono inj) room,?_⟩
  rw [←dist_eq_norm]
  exact lip.dist_le_mul _ (inj (room (mem_closedBall.mpr le_rfl))) _
    (inj (room (mem_closedBall_self dist_nonneg)))

end CutOverlaps.Distortion
