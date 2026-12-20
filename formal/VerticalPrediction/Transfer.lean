import VerticalPrediction.Waves
import VerticalPrediction.Risk

/-!
# Transfer of componentwise estimates to the risk of a finite forecast

The multiplier approximation and the norm of the residual are the
analytic inputs. The weights may depend on the component, always
using the same frequencies and degree budget at a fixed scale.
-/

namespace VerticalPrediction

open MeasureTheory Filter
noncomputable section

namespace Forecast

variable (p : Forecast) {μ : Measure ℝ} [IsFiniteMeasure μ]

abbrev Coeff := (i : Fin p.width) → Fin (p.degree i) → ℂ

def window := Finset.range (2 * 2^(p.gap+1))

def target (n j : ℕ) (x : ℝ) :=
  template (p.gap+1) p.offset (p.twist (p.future n x)) (cell (p.gap+1) x) j -
    p.base (p.future n x) j

lemma risk_comparison (n : ℕ) (majorant : ℕ → ℝ → ℝ) (D : ℝ)
    (hi : ∀ j ∈ p.window, Integrable (majorant j) μ)
    (hb : ∀ j ∈ p.window, (∫ x, majorant j x ∂μ) ≤ D)
    (hc : ∀ x, ∃ c : p.Coeff, ∀ j ∈ p.window,
      ‖packet p.frequencies c j - p.target n j x‖^2 ≤ majorant j x) :
    p.risk μ n ≤ 2 * D := by
  have hm : ∀ x, p.score n x ≤
      (∑ j ∈ p.window, majorant j x) / (2:ℝ)^(p.gap+1) := by
    intro x
    obtain ⟨c,h⟩ := hc x
    exact (p.best_le _ _ c).trans (div_le_div_of_nonneg_right
      (Finset.sum_le_sum h) (by positivity))
  have he := integral_mono (p.score_int n) ((integrable_finset_sum p.window hi).div_const
    ((2:ℝ)^(p.gap+1))) hm
  refine he.trans ?_
  rw [integral_div, integral_finset_sum _ hi, div_le_iff₀ (by positivity)]
  refine (Finset.sum_le_sum hb).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul, window, Finset.card_range]
  push_cast
  ring

variable {m : ℕ}

def mix (c : Fin m → p.Coeff) (a : Waves μ m) (x : ℝ) : p.Coeff :=
  fun b k => ∑ i, c i b k * a.entry i x

omit [IsFiniteMeasure μ] in
lemma mix_formula (c : Fin m → p.Coeff) (a : Waves μ m) (x : ℝ) (j : ℕ) :
    packet p.frequencies (p.mix c a x) j =
      a.combine (fun i => packet p.frequencies (c i) j) x := by
  simp only [packet, mix, Waves.combine, Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  ring

def residual (n : ℕ) (a : Waves μ m) (mult : ℕ → Fin m → ℂ) (j : ℕ) (x : ℝ) :=
  ‖a.combine (mult j) x - p.target n j x‖ ^ 2

theorem transfer (n : ℕ) (a : Waves μ m)
    (mult : ℕ → Fin m → ℂ) (c : Fin m → p.Coeff)
    (D : ℝ) (cost : Fin m → ℝ)
    (hi : ∀ j ∈ p.window, Integrable (p.residual n a mult j) μ)
    (hb : ∀ j ∈ p.window, (∫ x, p.residual n a mult j x ∂μ) ≤ D)
    (hc : ∀ j ∈ p.window, ∀ i, ‖packet p.frequencies (c i) j - mult j i‖^2 ≤ cost i) :
    p.risk μ n ≤ 4 * (D + ∑ i, cost i * a.mass i) := by
  let diff (j : ℕ) (i : Fin m) := packet p.frequencies (c i) j - mult j i
  let maj (j : ℕ) (x : ℝ) :=
    2 * ‖a.combine (diff j) x‖^2 + 2 * p.residual n a mult j x
  have hi' (j : ℕ) (hj : j ∈ p.window) : Integrable (maj j) μ :=
    ((a.expansion_int (diff j)).const_mul _).add ((hi j hj).const_mul _)
  have hb' (j : ℕ) (hj : j ∈ p.window) :
      (∫ x, maj j x ∂μ) ≤ 2 * (D + ∑ i, cost i * a.mass i) := by
    have hsum : (∑ i, ‖diff j i‖ ^ 2 * a.mass i) ≤ ∑ i, cost i * a.mass i :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hc j hj i) (a.mass_nonneg i)
    unfold maj
    rw [integral_add ((a.expansion_int (diff j)).const_mul _) ((hi j hj).const_mul _),
      integral_const_mul, integral_const_mul, a.energy_sum]
    linarith [hb j hj]
  have hm (x : ℝ) : ∃ b : p.Coeff, ∀ j ∈ p.window,
      ‖packet p.frequencies b j - p.target n j x‖^2 ≤ maj j x := by
    refine ⟨p.mix c a x,fun j _ => ?_⟩
    rw [p.mix_formula]
    have he : a.combine (diff j) x =
        a.combine (fun i => packet p.frequencies (c i) j) x - a.combine (mult j) x := by
      simp only [Waves.combine, diff, sub_mul, Finset.sum_sub_distrib]
    dsimp only [maj, residual]
    rw [he]
    exact scalar_triangle _ _ _
  exact (p.risk_comparison n maj _ hi' hb' hm).trans_eq (by ring)

end Forecast
end
end VerticalPrediction
