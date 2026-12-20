import SliceOscillations.Scalars.Distance

/-! For a continuous test, the whole prefix average is uniformly close
to its mean on the moving projected set. -/

noncomputable section
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
namespace SliceOscillations.Scalars.Oscillation

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Prefix Tests Distance

theorem inside (v : Circle) {k : ℕ} (w : Word k) {y : ℝ} (h : y ∈ N (v * spin k)) :
    branch v w y ∈ N v := by
  have a : branch v w y ∈ Y v w := by rw [Y_eq]; exact mem_image_of_mem _ h
  exact image_mono (GPBranchCount.inside w) a

theorem magnitude (v : Circle) {y : ℝ} (h : y ∈ N v) : |y| ≤ 25/2 := by
  obtain ⟨_,⟨x,rfl⟩,rfl⟩ := h
  exact ((projection_le v _).trans (tiny.code_bound x)).trans (by norm_num [tiny])

theorem small (v : Circle) {k : ℕ} (w : Word k) {y z : ℝ}
    (h : y ∈ N (v * spin k)) (g : z ∈ N (v * spin k)) :
    dist (branch v w y) (branch v w z) ≤ GPRecurrentDensity.r k := by
  rw [branch,branch,dist_add_left,Real.dist_eq,← mul_sub,abs_mul,abs_of_pos (rad_pos _),
    GPRecurrentDensity.r,mul_comm 25]
  exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
    (by linarith [magnitude _ h,magnitude _ g])) (rad_pos _).le

theorem spread (v : Circle) (f : BoundedContinuousFunction ℝ ℝ) {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ k in atTop, ∀ y ∈ N (v * spin k), ∀ z ∈ N (v * spin k),
      |avg v k f y - avg v k f z| ≤ ε := by
  have c : IsCompact (N v) := tiny.compact.image (continuous_project _)
  obtain ⟨δ,q,b⟩ := Metric.uniformContinuousOn_iff.mp
    (c.uniformContinuousOn_of_continuous f.continuous.continuousOn) ε p
  have a := (tendsto_nhdsWithin_iff.mp GPRecurrentDensity.shrinks).1
  filter_upwards [a.eventually (gt_mem_nhds q)] with k d y h z g
  rw [avg,avg,← mul_sub,← Finset.sum_sub_distrib,abs_mul,abs_of_pos (positive k)]
  refine le_trans ?_ (Prefix.normalize k ε).le
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (positive k).le
  refine Finset.sum_le_sum fun w _ => ?_
  rw [← Real.dist_eq]
  exact (b _ (inside v w h) _ (inside v w g) ((small v w h g).trans_lt d)).le

theorem uniform (v : Circle) (f : BoundedContinuousFunction ℝ ℝ) {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ k in atTop, d (v * spin k) (avg v k f) (flat (mean v f)) ≤ ε := by
  have a := Tests.continuous f
  filter_upwards [spread v f p] with k b
  let u := v * spin k
  let g := avg v k f
  have t : Test g := average a _ _
  refine pointwise u t (constant _) fun y hy => ?_
  have q := gap u (constant (g y)) t
  have low := pointwise u (constant (g y)) t (b y hy)
  have e : mean u (flat (g y)) = g y := by simp [mean,flat]
  have l : mean u g = mean v f := Bernoulli.preserves a v k
  rw [e,l] at q
  exact q.trans low

end SliceOscillations.Scalars.Oscillation
