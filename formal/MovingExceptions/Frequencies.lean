import MovingExceptions.MotionWeight
import MovingExceptions.KernelChart

/-! The coordinate frequency estimates in the Euclidean target are
uniform on any fixed annulus. -/
noncomputable section
namespace MovingExceptions.Strips
open Finset
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}

abbrev Target (k : ℕ) := EuclideanSpace ℝ (Fin k)

def coords (V : E →L[ℝ] Target k) (i : Fin k) : E →L[ℝ] ℝ :=
  (EuclideanSpace.proj i).comp V

theorem coords_norm (V : E →L[ℝ] Target k) (i : Fin k) : ‖coords V i‖ ≤ ‖V‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  exact (PiLp.norm_apply_le (V x) i).trans (V.le_opNorm x)

theorem coords_pair (V : E →L[ℝ] Target k) (θ : Target k) (x : E) :
    row (coords V) θ.ofLp x = ⟪θ,V x⟫ := by
  rw [eval_row]
  apply Eq.trans _ (EuclideanSpace.inner_eq_star_dotProduct θ (V x)).symm
  unfold dotProduct
  apply sum_congr rfl
  intro i _
  change θ i * V x i = V x i * star (θ i)
  rw [star_trivial,mul_comm]

theorem small_coord (θ : Target k) (i : Fin k) : |θ i| ≤ ‖θ‖ := by
  rw [← Real.norm_eq_abs]
  exact PiLp.norm_apply_le θ i

theorem large_coord (θ : Target k) {h : ℝ} (hh : 0 < h) (hθ : h ≤ ‖θ‖) :
    ∃ i, h/(k+1:ℝ) ≤ |θ i| := by
  have h₁ : 0 < (k:ℝ)+1 := by positivity
  by_contra! ht
  have hl : ‖θ‖^2 ≤ k*(h/(k+1:ℝ))^2 := by
    rw [EuclideanSpace.norm_eq,Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
    calc
      _ ≤ ∑ _ : Fin k, (h/(k+1:ℝ))^2 := by
        refine sum_le_sum fun i _ => ?_
        rw [Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (ht i).le 2
      _ = _ := by simp
  have hlt : (k:ℝ) < ((k:ℝ)+1)^2 := by nlinarith [Nat.cast_nonneg (α:=ℝ) k]
  have hle := hl.trans_lt (mul_lt_mul_of_pos_right hlt (by positivity))
  rw [← mul_pow,mul_div_cancel₀ _ h₁.ne'] at hle
  exact hle.not_ge (pow_le_pow_left₀ hh.le hθ 2)

end MovingExceptions.Strips
