import CutOverlaps.LocalTariff
import CutOverlaps.CurrentReading

/-! Scalar first-moment cost for a vector of signed differences of
integer cell labels. All constants in this module are independent of
the window length. -/

noncomputable section
open MeasureTheory Finset
open scoped Classical
namespace CutOverlaps.Dictionary.Tariff
open Transfer

variable {K : Type*} [Fintype K]

def diff (u : ℕ) (x y : Space K) :=
  (Natural.grid K).cell u x - (Natural.grid K).cell u y

def dim (K : Type*) [Fintype K] := (Fintype.card K:ℝ)/Real.log 2

theorem dim_nn : 0 ≤ dim K := div_nonneg (Nat.cast_nonneg _) log_two_pos.le

theorem difference (u : ℕ) (x y : Space K) :
    size (diff u x y) ≤ dim K * (1+(2:ℝ)^u*dist x y) := by
  have s (i : K) : |(diff u x y i:ℝ)| ≤ 1+(2:ℝ)^u*dist x y := by
    have t := mul_le_mul_of_nonneg_left (PiLp.dist_apply_le x y i)
      (by positivity : 0 ≤ (2:ℝ)^u)
    rw [Real.dist_eq] at t
    have h : |(2:ℝ)^u*(x i-y i)| ≤ (2:ℝ)^u*dist x y := by
      rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (2:ℝ)^u)]
      exact t
    have b := abs_le.mp h
    simp only [diff,Pi.sub_apply,Natural.label,Int.cast_sub]
    rw [abs_le]
    constructor <;> linarith only [Int.floor_le ((2:ℝ)^u*x i),Int.floor_le ((2:ℝ)^u*y i),
      Int.lt_floor_add_one ((2:ℝ)^u*x i),Int.lt_floor_add_one ((2:ℝ)^u*y i),b.1,b.2]
  refine (sum_le_sum fun i _ => div_le_div_of_nonneg_right (s i) log_two_pos.le).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul,dim]
  ring

theorem divided_difference (t D : ℕ) (x y : Space K) :
    size (diff (t+D) x y) / 2^D ≤ dim K * (1+(2:ℝ)^t*dist x y) := by
  rw [div_le_iff₀ (by positivity)]
  apply (difference _ _ _).trans
  rw [pow_add,mul_assoc (dim K)]
  have pow : 1 ≤ (2:ℝ)^D := one_le_pow₀ (by norm_num)
  exact mul_le_mul_of_nonneg_left (by linarith only [pow]) dim_nn

theorem same_grid (θ : K → Fin 3) {n : ℕ} {x y : Space K}
    (e : (Reference.grid θ).cell n x = (Reference.grid θ).cell n y)
    (D : ℕ) :
    size ((Reference.grid θ).cell (n+D) x - (Reference.grid θ).cell (n+D) y)/2^D ≤
      dim K*(1+extent K) := by
  rw [Layout.shift_label θ (n+D),Layout.shift_label θ (n+D)]
  refine (divided_difference n D (x-Layout.physical θ) (y-Layout.physical θ)).trans ?_
  rw [dist_sub_right]
  exact mul_le_mul_of_nonneg_left (add_le_add_right ((Reference.grid θ).small _ _ _ e) 1)
    dim_nn

end CutOverlaps.Dictionary.Tariff
