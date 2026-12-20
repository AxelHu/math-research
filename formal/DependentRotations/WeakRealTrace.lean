import DependentRotations.WeakLieBracket
import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# Real trace and strict negativity on a skew operator near the identity
-/

noncomputable section
namespace DependentRotations.Mixing
open Finset

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def opTrace : (E →L[ℝ] E) →ₗ[ℝ] ℝ :=
  (LinearMap.trace ℝ E).comp (ContinuousLinearMap.coeLM ℝ)

theorem opTrace_comm (X Y : E →L[ℝ] E) : opTrace (X*Y) = opTrace (Y*X) :=
  LinearMap.trace_mul_comm ℝ X.toLinearMap Y.toLinearMap

theorem opTrace_bracket (X Y Z : E →L[ℝ] E) :
    opTrace ((X*Y - Y*X)*Z) = opTrace (X*(Y*Z - Z*Y)) := by
  rw [sub_mul,mul_sub,map_sub,map_sub,mul_assoc,mul_assoc Y,opTrace_comm Y (X*Z),mul_assoc]

theorem inner_near_one_pos {a : E →L[ℝ] E} (ha : ‖a-1‖ < 1)
    {x : E} (hx : x ≠ 0) : 0 < inner ℝ x (a x) := by
  have hp : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have ht : ‖(a-1) x‖ < ‖x‖ := by
    apply ((a-1).le_opNorm x).trans_lt
    simpa only [one_mul] using mul_lt_mul_of_pos_right ha hp
  have he := (abs_real_inner_le_norm x ((a-1) x)).trans_lt (mul_lt_mul_of_pos_left ht hp)
  rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,inner_sub_right,
    real_inner_self_eq_norm_sq,abs_lt] at he
  nlinarith

theorem SkewReal.eq_zero_of_trace [FiniteDimensional ℝ E] {X a : E →L[ℝ] E}
    (hX : SkewReal X) (ha : ‖a-1‖ < 1) (h : opTrace (X*X*a) = 0) : X = 0 := by
  let b := stdOrthonormalBasis ℝ E
  rw [mul_assoc,opTrace_comm X (X*a),mul_assoc] at h
  change LinearMap.trace ℝ E (X*(a*X)).toLinearMap = 0 at h
  rw [LinearMap.trace_eq_sum_inner _ b] at h
  have hi (x : E) : inner ℝ x (X (a (X x))) = -inner ℝ (X x) (a (X x)) := by
    linarith [hX x (a (X x))]
  have hn (x : E) : inner ℝ x (X (a (X x))) ≤ 0 := by
    rw [hi]
    by_cases hx : X x = 0
    · simp [hx]
    · exact neg_nonpos.mpr (inner_near_one_pos ha hx).le
  have he := (sum_eq_zero_iff_of_nonpos (fun i _ => hn (b i))).mp h
  apply ContinuousLinearMap.coe_injective
  apply b.toBasis.ext
  intro i
  rw [OrthonormalBasis.coe_toBasis]
  change X (b i) = 0
  by_contra hx
  have hh := he i (mem_univ i)
  rw [hi,neg_eq_zero] at hh
  exact (inner_near_one_pos ha hx).ne' hh

end DependentRotations.Mixing
