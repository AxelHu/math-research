import EntropySecondOrder.Flow
import EntropySecondOrder.Cylinder
import EntropyIncrements.Integral

/-!
# The backward estimate by a scalar penalty

On [a,b] let R be a primitive of the rate, and let T be a primitive
of Q. The endpoint penalties are reciprocal. We use one affine tangent
to the matrix equation at a time.
-/

noncomputable section
open scoped RealInnerProductSpace
open Real Filter Set

namespace EntropySecondOrder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
open MeasureTheory
open scoped Topology

namespace Flow

variable {P : Frame E} (U : Flow P)

def objective (w T : ℝ → ℝ) (t : ℝ) (z : E) :=
  ⟪P.e+z,U.A t (P.e+z)⟫ + w t * ⟪z,z⟫ + 2 * T t

theorem objective_cont {w T : ℝ → ℝ} (hw : Continuous w) (hT : Continuous T) :
    Continuous (fun y : ℝ × E => U.objective w T y.1 y.2) := by
  have he : Continuous (fun y : ℝ × E => P.e + y.2) := continuous_const.add continuous_snd
  exact ((he.inner ((U.cont.comp continuous_fst).clm_apply he)).add
    ((hw.comp continuous_fst).mul (continuous_snd.inner continuous_snd))).add
      (continuous_const.mul (hT.comp continuous_fst))

theorem objective_path {w T : ℝ → ℝ} (t : ℝ) (z : E)
    (hw : 0 < w t) (dw : HasDerivAt w ((-4 * U.rate t) * w t) t)
    (dT : HasDerivAt T (U.Q t) t) :
    ∃ g : ℝ → E, ∃ d : ℝ, g t = z ∧ 0 ≤ d ∧
      HasDerivAt (fun s => U.objective w T s (g s)) d t := by
  let v := P.speed (U.A t) z
  let g : ℝ → E := fun s => z + (s-t) • v
  have hg : g t = z := by simp [g]
  have dg : HasDerivAt g v t := by
    simpa only [one_smul] using
      ((((hasDerivAt_id' t).sub_const t).smul_const v).const_add z)
  have du := dg.const_add P.e
  have dX := du.inner ℝ ((U.deriv t).clm_apply du)
  have h := (dX.fun_add (dw.mul (dg.inner ℝ dg))).fun_add (dT.const_mul 2)
  refine ⟨g,_,hg,?_,h⟩
  rw [hg]
  exact P.penalty (U.contra t) (U.riccati t) (U.avg t) hw z

variable [FiniteDimensional ℝ E]

theorem weighted_interval {a b : ℝ} (hab : a ≤ b) {w T : ℝ → ℝ}
    (hw : ∀ t, 0 < w t) (dw : ∀ t, HasDerivAt w ((-4 * U.rate t) * w t) t)
    (dT : ∀ t, HasDerivAt T (U.Q t) t) (h₀ : T a = 0) (hinv : (w a)⁻¹ = w b) :
    U.x a - 2 * w b ≤ 2 * T b := by
  have cw : Continuous w := continuous_iff_continuousAt.mpr fun t => (dw t).continuousAt
  have ct : Continuous T := continuous_iff_continuousAt.mpr fun t => (dT t).continuousAt
  have dec : Antitone w := antitone_of_hasDerivAt_nonpos dw (fun t =>
    mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (U.rate_nonneg t)) (hw t).le)
  have inc : Monotone T := monotone_of_hasDerivAt_nonneg dT (fun t => (U.q_bounds t).1)
  have hw₁ : U.x a - w b ≤ 1 :=
    (sub_le_self _ (hw b).le).trans (U.x_bounds a).2
  have hh := cylinder hab hw₁ (hw b) (U.objective_cont cw ct)
    (fun t ht z => by
      have haux := mul_le_mul_of_nonneg_right (dec ht.2) (sq_nonneg ‖z‖)
      have hpos : 0 ≤ T t := h₀ ▸ inc ht.1
      unfold objective
      rw [real_inner_self_eq_norm_sq]
      linarith only [haux,hpos,(U.contra t).nonneg (P.e+z)])
    (fun z => by
      unfold objective
      rw [h₀, mul_zero, add_zero, ← hinv]
      exact P.floor_bound (U.contra a) z (hw a))
    (fun t _ z => U.objective_path t z (hw t) (dw t) (dT t)) (-P.e)
  simp only [objective, add_neg_cancel, map_zero, inner_zero_left, zero_add,
    inner_neg_left, inner_neg_right, neg_neg, P.dot, mul_one] at hh
  linarith only [hh]

theorem interval {a b : ℝ} (hab : a ≤ b) :
    U.x a - 2 * exp (-2 * ∫ t in a..b, U.rate t) ≤
      2 * ∫ t in a..b, U.Q t := by
  let T := fun t => ∫ u in a..t, U.Q u
  let R := fun t => ∫ u in a..t, U.rate u
  let w := fun t => exp (2 * R b - 4 * R t)
  have dR : ∀ t, HasDerivAt R (U.rate t) t :=
    EntropyIncrements.area_deriv ⟨_,U.contRate⟩ a
  have dT : ∀ t, HasDerivAt T (U.Q t) t :=
    EntropyIncrements.area_deriv ⟨_,U.contQ⟩ a
  have dw : ∀ t, HasDerivAt w ((-4 * U.rate t) * w t) t := by
    intro t
    have h := (((dR t).const_mul 4).const_sub (2 * R b)).exp
    convert h using 1
    unfold w
    ring
  have inv : (w a)⁻¹ = w b := by
    have ha : R a = 0 := intervalIntegral.integral_same
    unfold w
    rw [← exp_neg,ha]
    congr 1
    ring
  have h := U.weighted_interval (w := w) hab (fun _ => exp_pos _) dw dT
    (show T a = 0 from intervalIntegral.integral_same) inv
  have hw : w b = exp (-2 * R b) := by unfold w; congr 1; ring
  rw [hw] at h
  exact h

end Flow

end EntropySecondOrder
