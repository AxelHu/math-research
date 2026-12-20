import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

noncomputable section
namespace VariationTests
open Finset Real
open scoped InnerProductSpace

/-! A weighted row bound on one time block, followed by the cost of
combining the blocks. The coordinates of the inner product space may
include the uniform measure on branches. -/

variable {ι D E : Type*} [Fintype D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def blend (p : D → ℝ) (v : D → E) : E := ∑ a, p a • v a

theorem blend_inner (p q : D → ℝ) (v w : D → E) (K : ℝ)
    (hc : ∀ a b, |⟪v a, w b⟫_ℝ| ≤ K) :
    ⟪blend p v, blend q w⟫_ℝ ≤ K * (∑ a, |p a|) * ∑ b, |q b| := by
  rw [blend, blend, sum_inner, mul_assoc, sum_mul, mul_sum]
  refine sum_le_sum fun a _ => ?_
  rw [inner_sum, mul_sum, mul_sum]
  refine sum_le_sum fun b _ => ?_
  rw [real_inner_smul_left, real_inner_smul_right]
  calc
    _ ≤ _ := le_abs_self _
    _ = |p a| * (|q b| * |⟪v a, w b⟫_ℝ|) := by rw [abs_mul, abs_mul]
    _ ≤ |p a| * (|q b| * K) := by gcongr; exact hc _ _
    _ = _ := by ring

theorem block_bound (S : Finset ι) (v : ι → E) (h : ι → ℝ)
    (K : ι → ι → ℝ) (L : ℝ)
    (ks : ∀ i j, K i j = K j i) (kn : ∀ i j, 0 ≤ K i j)
    (hr : ∀ i ∈ S, ∑ j ∈ S, K i j ≤ L)
    (hc : ∀ i ∈ S, ∀ j ∈ S, ⟪v i, v j⟫_ℝ ≤ K i j * h i * h j) :
    ‖∑ i ∈ S, v i‖ ^ 2 ≤ L * ∑ i ∈ S, h i ^ 2 := by
  have hrow : (∑ i ∈ S, ∑ j ∈ S, K i j * h i ^ 2) ≤ L * ∑ i ∈ S, h i ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (hr i hi) (sq_nonneg _)
  have hcol : (∑ i ∈ S, ∑ j ∈ S, K i j * h j ^ 2) ≤ L * ∑ i ∈ S, h i ^ 2 := by
    rw [sum_comm]
    refine le_trans (le_of_eq ?_) hrow
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [ks j i]
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  simp_rw [inner_sum]
  calc
    _ ≤ ∑ i ∈ S, ∑ j ∈ S, (K i j * h i ^ 2 + K i j * h j ^ 2) / 2 := by
      refine sum_le_sum fun i hi => sum_le_sum fun j hj => (hc i hi j hj).trans ?_
      nlinarith [mul_nonneg (kn i j) (sq_nonneg (h i - h j))]
    _ ≤ _ := by
      simp_rw [← sum_div, sum_add_distrib]
      linarith

omit [InnerProductSpace ℝ E] in
theorem group_norm (S : Finset ι) (v : ι → E) :
    ‖∑ i ∈ S, v i‖ ^ 2 ≤ S.card * ∑ i ∈ S, ‖v i‖ ^ 2 := by
  calc
    _ ≤ (∑ i ∈ S, ‖v i‖)^2 := by gcongr; exact norm_sum_le _ _
    _ ≤ _ := by
      simpa using sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun i => ‖v i‖)

omit [InnerProductSpace ℝ E] in
theorem grouped_bound {B : Type*} [Fintype B] [DecidableEq B]
    (S : Finset ι) (g : ι → B) (v : ι → E) (h : ι → ℝ) (L : ℝ)
    (one : ∀ b, ‖∑ i ∈ S.filter (fun i => g i = b), v i‖ ^ 2 ≤
      L * ∑ i ∈ S.filter (fun i => g i = b), h i ^ 2) :
    ‖∑ i ∈ S, v i‖ ^ 2 ≤ (Fintype.card B : ℝ) * L * ∑ i ∈ S, h i ^ 2 := by
  rw [← sum_fiberwise S g v, ← sum_fiberwise S g (fun i => h i ^ 2),
    mul_assoc, mul_sum]
  refine (group_norm univ _).trans ?_
  rw [card_univ]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun b _ => one b) (by positivity)

end VariationTests
