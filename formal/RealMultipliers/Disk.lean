import RealMultipliers.Mobius

/-! The explicit example satisfies the original complex domain hypotheses. -/

noncomputable section
open Set Metric
namespace RealMultipliers.Example
open Letter
def disk : Set ℂ := ball 0 1

@[simp] theorem mem_disk {z : ℂ} : z ∈ disk ↔ ‖z‖ < 1 := by simp [disk]

theorem disk_domain : Domain disk :=
  ⟨isOpen_ball, (convex_ball (0 : ℂ) 1).isConnected ⟨0, mem_ball_self one_pos⟩,
    isBounded_ball⟩

namespace Parameters
variable {r b c : ℝ} {z : ℂ} (A : Parameters r b c)
include A

theorem denom (hz : z ∈ disk) : 1-b ≤ ‖(1:ℂ)+b*z‖ := by
  have h := norm_sub_norm_le (1 : ℂ) (-(b*z))
  rw [sub_neg_eq_add, norm_one, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos A.first] at h
  exact (sub_le_sub_left (mul_le_of_le_one_right A.first.le (mem_disk.mp hz).le) _).trans h

theorem denominator_ne (hz : z ∈ disk) : (1:ℂ)+b*z ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le (by linarith [A.left, A.pos]) (A.denom hz))

theorem norm_bound (i : Letter) (hz : z ∈ disk) :
    ‖maps r b c i z‖ ≤ max (r/(1-b)) (r+c) := by
  have hr := A.pos
  have hc := A.second
  have hm : ‖(r:ℂ)*z‖ ≤ r := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    exact mul_le_of_le_one_right hr.le (mem_disk.mp hz).le
  cases i with
  | R => exact (hm.trans (le_add_of_nonneg_right hc.le)).trans (le_max_right _ _)
  | F =>
    rw [maps, norm_div]
    have hden : 0 < 1-b := by linarith [A.left]
    have he := A.denom hz
    apply le_trans _ (le_max_left _ _)
    gcongr
  | G =>
    apply le_trans _ (le_max_right _ _)
    exact (norm_add_le _ _).trans (add_le_add hm (by simp [abs_of_pos hc]))

theorem inner (i : Letter) : closure (maps r b c i '' disk) ⊆ disk := by
  have hr := A.pos
  have hs : max (r/(1-b)) (r+c) < 1 := by
    rw [max_lt_iff, div_lt_iff₀ (by linarith [A.left])]
    constructor <;> linarith [A.left, A.right]
  refine (closure_minimal ?_ isClosed_closedBall).trans (closedBall_subset_ball hs)
  rintro _ ⟨z,hz,rfl⟩
  rw [mem_closedBall, dist_zero_right]
  exact A.norm_bound i hz

theorem injective (i : Letter) : InjOn (maps r b c i) disk := by
  have hr : (r:ℂ) ≠ 0 := by exact_mod_cast A.pos.ne'
  intro x hx y hy h
  cases i with
  | R => exact mul_left_cancel₀ hr h
  | G => exact mul_left_cancel₀ hr (add_right_cancel h)
  | F =>
    have e := (div_eq_div_iff (A.denominator_ne hx) (A.denominator_ne hy)).mp h
    apply mul_left_cancel₀ hr
    linear_combination e

theorem analytic (i : Letter) : AnalyticOnNhd ℂ (maps r b c i) disk := by
  intro z hz
  cases i with
  | R => exact analyticAt_const.mul analyticAt_id
  | G => exact (analyticAt_const.mul analyticAt_id).add analyticAt_const
  | F =>
    exact (analyticAt_const.mul analyticAt_id).div
      (analyticAt_const.add (analyticAt_const.mul analyticAt_id)) (A.denominator_ne hz)

theorem family : Family disk (maps r b c) := by
  refine ⟨disk_domain, fun i =>
    ⟨fun _ hz => A.inner i (subset_closure (mem_image_of_mem _ hz)),
      A.injective i, A.analytic i, A.inner i⟩, ?_⟩
  intro p _
  by_cases h : maps r b c R p = p
  · refine ⟨G, ?_⟩
    change (r:ℂ)*p + c ≠ p
    rw [show (r:ℂ)*p = p from h]
    simp [A.second.ne']
  · exact ⟨R,h⟩

end Parameters
end RealMultipliers.Example
