import EntropySubgroups.Circle.Convolution
import EntropySubgroups.Information.Variational

/-!
# Data processing by periodic smoothing

For each fixed value of the first input, test the discrete channel
with the density ratio averaged over the wrapped Gaussian. The tests
have average one at every possible output, including outputs outside
the support of the discrete sum.
-/

noncomputable section

open Finset MeasureTheory ProbabilityTheory Real
open EntropyIncrements.Gauss
namespace EntropySubgroups.Circle
open Heat

variable {Ω Ξ G : Type*} [Fintype Ω] [Fintype Ξ] [AddCommGroup G]
variable (w : Ω → ℝ) (v : Ξ → ℝ) (U : Ω → ℝ) (V : Ξ → ℝ)
variable (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1)
  (hv : ∀ i, 0 < v i) (ht : ∑ i, v i = 1)
include hw hs hv ht

theorem ratio_normalized (t y : ℝ) :
    (∑ i, w i * eval t y (ratio w v U V t i)) = 1 := by
  have hi (i : Ω) : Continuous (fun x => w i * (k t (x-y) * ratio w v U V t i x)) :=
    continuous_const.mul ((kc t y).mul (ratio_cont w v U V hw hs hv ht t i))
  calc
    _ = ∫ x in (0:ℝ)..1, ∑ i, w i * (k t (x-y) * ratio w v U V t i x) := by
      rw [intervalIntegral.integral_finset_sum (fun i _ => (hi i).intervalIntegrable _ _)]
      simp only [eval, intervalIntegral.integral_const_mul]
    _ = ∫ x in (0:ℝ)..1, k t (x-y) := by
      apply intervalIntegral.integral_congr
      intro x _
      simp only [mul_left_comm (w _) (k _ _), ← mul_sum, ratio_sum w v U V hw hs hv ht, mul_one]
    _ = 1 := integral_k t y

theorem h_gain_le (Y : Ω → G) (W : Ξ → G) (χ : G →+ Torus)
    (hu : ∀ i, (U i : Torus) = χ (Y i)) (hz : ∀ j, (V j : Torus) = χ (W j)) (t : ℝ) :
    h (pairWeight w v) (plus U V) t - h v V t ≤ gain w v Y W := by
  let F (i : Ω) (z : G) := eval t (repr₁ (χ z)) (ratio w v U V t i)
  have hp (i : Ω) (z : G) : 0 < F i z :=
    eval_pos (ratio_cont w v U V hw hs hv ht t i)
      (ratio_pos w v U V hw hs hv ht t i) _ _
  have ha (z : G) : (∑ i, w i * F i z) ≤ 1 :=
    (ratio_normalized w v U V hw hs hv ht t _).le
  have hb := gain_test w v Y W hw hs hv ht F 1 zero_lt_one
    (fun i z => (hp i z).le) (fun i j => hp i _) ha
  rw [log_one, add_zero] at hb
  rw [← ratio_entropy w v U V hw hs hv ht]
  refine le_trans (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hv j).le) (hw i).le) hb
  have he : ((U i + V j : ℝ) : Torus) = (repr₁ (χ (Y i + W j)) : Torus) := by
    rw [AddCircle.coe_add, hu, hz, repr₁_eq, map_add]
  rw [eval_congr he]
  exact eval_log_le (ratio_cont w v U V hw hs hv ht t i)
    (ratio_pos w v U V hw hs hv ht t i) _ _

theorem h_part_le (Y : Ω → G) (W : Ξ → G) (χ : G →+ Torus)
    (hu : ∀ i, (U i : Torus) = χ (Y i)) (hz : ∀ j, (V j : Torus) = χ (W j)) (t : ℝ) :
    h w U t - h v V t ≤ gain w v Y W := by
  have hl := h_plus_ge v w V U hv ht hw hs t
  rw [h_swap] at hl
  exact (sub_le_sub_right hl _).trans (h_gain_le w v U V hw hs hv ht Y W χ hu hz t)

end EntropySubgroups.Circle
