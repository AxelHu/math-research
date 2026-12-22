import CutOverlaps.HistoryNewton

/-! Real polynomial approximation for arbitrary complex quadratic
vector fields, on a fixed disk disjoint from the real axis. -/
noncomputable section
open Set Metric Filter Topology HolomorphicOverlaps AnalyticOverlaps.Field
open scoped Classical
namespace CutOverlaps.History

open Polynomial

def model (a b c : ℝ) := C a + C b * X + C c * X^2

lemma eval_model (a b c : ℝ) (z : ℂ) :
    evaluate (model a b c) z = quadratic a b c z := by
  simp only [model,evaluate,quadratic,eval₂_mul,eval₂_add,eval₂_C,eval₂_X,
    eval₂_pow]
  rfl

lemma model_diff (a b c : ℂ) (P : ℝ[X]) (z : ℂ) :
    evaluate (model a.re b.re c.re + P * model a.im b.im c.im) z - quadratic a b c z =
      (evaluate P z-Complex.I) * quadratic a.im b.im c.im z := by
  have eq : quadratic a b c z = quadratic a.re b.re c.re z +
      Complex.I * quadratic a.im b.im c.im z := by
    unfold quadratic
    linear_combination -(Complex.re_add_im a) - z * (Complex.re_add_im b) -
      z^2 * (Complex.re_add_im c)
  rw [eq,show evaluate (model a.re b.re c.re + P * model a.im b.im c.im) z =
      evaluate (model a.re b.re c.re) z + evaluate P z * evaluate (model a.im b.im c.im) z by
        simp only [evaluate,eval₂_add,eval₂_mul],eval_model,eval_model]
  ring

lemma quadratic_analytic (a b c : ℂ) (K : Set ℂ) :
    AnalyticOnNhd ℂ (quadratic a b c) K := by
  intro z _
  unfold quadratic
  fun_prop

theorem upper_polynomial {t ε : ℝ} (ht : 0 < t) (he : 0 < ε) (a b c : ℂ) :
    ∃ P : ℝ[X], ∀ z ∈ closedBall (upper t) (t/4),
      ‖evaluate P z - quadratic a b c z‖ ≤ ε := by
  obtain ⟨M,bound⟩ := (isCompact_closedBall (upper t) (t/4)).exists_bound_of_continuousOn
    (quadratic_analytic a.im b.im c.im _).continuousOn
  have zero : Tendsto (fun n : ℕ => (1/2:ℝ)^n * (1/4) * M) atTop (𝓝 0) := by
    simpa only [zero_mul] using ((tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_const (1/4)).mul_const M
  obtain ⟨n,small⟩ := (zero.eventually (gt_mem_nhds he)).exists
  refine ⟨model a.re b.re c.re + iterateI t n * model a.im b.im c.im,?_⟩
  intro z hz
  rw [model_diff,norm_mul]
  exact (mul_le_mul (iterateI_error ht n hz) (bound z hz) (norm_nonneg _)
    (by positivity)).trans small.le

end CutOverlaps.History
