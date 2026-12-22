import EntropyIncrements.Variance.Rectangles

/-!
# Uniform estimates for finite projections

The raw second moment dominates both the square of the mean and
the projected variance. We use these estimates before integration
and before taking limits.
-/

noncomputable section
open Finset Filter Real
open scoped Topology

namespace EntropyIncrements.Gauss.Factors

namespace Factor
universe u v
variable {G : Type v} (F : Factor.{u} G)

variable (n : ℕ) (f : F.Label → ℝ)

theorem finite_nonneg : 0 ≤ F.law.finiteProjected F.swap F.rectangles n f := by
  rw [F.cut_projected_eq]
  exact sum_nonneg fun a _ => mul_nonneg (F.wn_pos n a).le (sq_nonneg _)

theorem finite_le :
    F.law.finiteProjected F.swap F.rectangles n f ≤
      F.law.cut F.rectangles n (fun i => f i^2) - (F.law.cut F.rectangles n f)^2 := by
  rw [Law.finiteProjected,F.projection_square,F.cut_eq n (fun i => f i^2)]
  exact sub_le_sub (proj_sq_le (F.v_pos n) (F.v_sum n) kept (f ∘ F.liftRow n)) le_rfl

theorem first_le_second :
    (F.law.cut F.rectangles n f)^2 ≤ F.law.cut F.rectangles n (fun i => f i^2) :=
  sub_nonneg.mp ((F.finite_nonneg n f).trans (F.finite_le n f))

theorem finite_le_second :
    F.law.finiteProjected F.swap F.rectangles n f ≤ F.law.cut F.rectangles n (fun i => f i^2) :=
  (F.finite_le n f).trans (sub_le_self _ (sq_nonneg _))

def cutCond (a : F.Label) := F.law.cut F.rectangles n (fun b => f (F.swap (a,b)))

theorem cutCond_lift (a : F.row n) :
    F.cutCond n f (F.liftRow n a) = proj (F.v n) kept (f ∘ F.liftRow n) a := by
  rw [cutCond,F.cut_eq]
  simp only [F.swap_lift,proj,Function.comp_apply]

theorem cutCond_mean :
    F.law.cut F.rectangles n (F.cutCond n f) = F.law.cut F.rectangles n f := by
  rw [F.cut_eq,F.cut_eq]
  simp_rw [F.cutCond_lift]
  simpa only [mul_one,Function.comp_apply] using
    proj_test (F.v_sum n) kept (f ∘ F.liftRow n) (fun _ => 1) (fun _ _ _ => rfl)

theorem cutCond_second :
    F.law.cut F.rectangles n (fun i => F.cutCond n f i ^ 2) =
      F.law.copies.cut F.rectangles.copies n (Law.cross F.swap f) := by
  rw [F.cut_eq,F.projection_square]
  simp_rw [F.cutCond_lift]

theorem cutCond_bound {M : ℝ} (hf : ∀ i, |f i| ≤ M) (a : F.Label) :
    |F.cutCond n f a| ≤ M := by
  rw [cutCond,F.cut_eq]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i, F.wn n i * M := by
      refine sum_le_sum fun i _ => ?_
      rw [abs_mul,abs_of_pos (F.wn_pos n i)]
      exact mul_le_mul_of_nonneg_left (hf _) (F.wn_pos n i).le
    _ = _ := by rw [← sum_mul,F.wn_sum,one_mul]

end Factor

end EntropyIncrements.Gauss.Factors
