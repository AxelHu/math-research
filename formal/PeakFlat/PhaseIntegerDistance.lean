import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.Round
import Mathlib.Tactic

/-! Square-summability of circle phase errors implies the square-summability
of the genuine nearest-integer residuals used by the Pisot theorem. -/
noncomputable section
namespace PeakFlat.PhaseIntegerDistance
open Filter Topology

def phase (x : ℝ) : ℂ := Complex.exp ((x:ℂ)*(2*(Real.pi:ℂ)*Complex.I))

theorem phase_period_int (x : ℝ) (k : ℤ) : phase (x-(k:ℝ))=phase x := by
  unfold phase
  rw [Complex.ofReal_sub, Complex.ofReal_intCast, sub_mul, Complex.exp_sub,
    Complex.exp_int_mul_two_pi_mul_I, div_one]

theorem nearest_integer_distance_le_phase (x : ℝ) :
    4*|x-(round x:ℝ)| ≤ ‖phase x-1‖ := by
  let t := x-(round x:ℝ)
  have ht : |t|≤1/2 := abs_sub_round x
  have hπ := Real.pi_pos
  have hθ : |Real.pi*t|≤Real.pi/2 := by
    rw [abs_mul, abs_of_pos hπ]
    nlinarith only [mul_le_mul_of_nonneg_left ht hπ.le]
  have H := Real.mul_abs_le_abs_sin hθ
  rw [abs_mul,abs_of_pos hπ,show 2/Real.pi*(Real.pi*|t|)=2*|t| by field_simp] at H
  rw [←phase_period_int x (round x)]
  change 4*|t|≤‖Complex.exp ((t:ℂ)*(2*(Real.pi:ℂ)*Complex.I))-1‖
  rw [show (t:ℂ)*(2*(Real.pi:ℂ)*Complex.I)=Complex.I*((2*Real.pi*t:ℝ):ℂ) by push_cast; ring,
    Complex.norm_exp_I_mul_ofReal_sub_one, show 2*Real.pi*t/2=Real.pi*t by ring,
    norm_mul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ)≤2),Real.norm_eq_abs]
  linarith only [H]

theorem nearest_integer_square_summable (x : ℕ → ℝ)
    (h : Summable (fun n => ‖phase (x n)-1‖^2)) :
    Summable (fun n => |x n-(round (x n):ℝ)|^2) := by
  refine h.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => ?_)
  apply (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr
  linarith only [nearest_integer_distance_le_phase (x n),abs_nonneg (x n-(round (x n):ℝ))]

theorem eventually_near_integers (x : ℕ → ℝ)
    (h : Summable (fun n => ‖phase (x n)-1‖^2)) (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ n in atTop,∃ k : ℤ,|x n-(k:ℝ)|<ε := by
  have H := (nearest_integer_square_summable x h).tendsto_atTop_zero
  filter_upwards [H.eventually_lt_const (show 0<ε^2 by positivity)] with n hn
  exact ⟨round (x n),(sq_lt_sq₀ (abs_nonneg _) hε.le).mp hn⟩

#print axioms nearest_integer_distance_le_phase
#print axioms nearest_integer_square_summable
#print axioms eventually_near_integers
end PeakFlat.PhaseIntegerDistance
