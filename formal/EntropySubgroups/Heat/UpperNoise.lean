import EntropySubgroups.Circle.Observation
import EntropySubgroups.Heat.Entropy

/-!
# Entropy of the wrapped noise

The lift actually used by the generating Gaussian lower bounds the
wrapped density. Testing its logarithm against that Gaussian proves the
entropy bound without an asymptotic expansion of the kernel.
-/

noncomputable section

open Finset MeasureTheory Real
open EntropyIncrements.Gauss EntropySubgroups.Circle

namespace EntropySubgroups.Heat

def noiseH (t : ℝ) : ℝ :=
  -(∫ x in (0 : ℝ)..1, k t x * log (k t x))

theorem noiseH_eq_h_zero {Ω : Type*} [Fintype Ω] (w : Ω → ℝ)
    (hs : ∑ i, w i = 1) (t : ℝ) : noiseH t = h w 0 t := by
  simp only [noiseH, h, p, Pi.zero_apply, sub_zero, ← sum_mul, hs, one_mul]

theorem noiseH_eq_h_singleton : noiseH = h (fun _ : Unit => 1) 0 :=
  funext (noiseH_eq_h_zero _ (by simp))

theorem noiseH_derivative (t : ℝ) :
    HasDerivAt noiseH (-J (fun _ : Unit => 1) 0 t) t := by
  rw [noiseH_eq_h_singleton]
  exact h_derivative _ _ (fun _ => zero_lt_one) (by simp) t

theorem noiseH_continuous : Continuous noiseH :=
  continuous_iff_continuousAt.mpr fun t => (noiseH_derivative t).continuousAt

theorem integral_log_noise (t : ℝ) :
    (∫ g, log (k t (obs t 0 g)) ∂std) = -noiseH t := by
  have hc := (k_continuous t).log (fun x => (k_pos t x).ne')
  have hp := (k_periodic t).comp log
  simpa only [noiseH, sub_zero, neg_neg] using test_k hc hp t 0

theorem shift_log_noise (t y : ℝ) :
    (∫ x in (0 : ℝ)..1, k t (x - y) * log (k t (x - y))) = -noiseH t := by
  have hc : Continuous (fun x => k t (x - y)) :=
    (k_continuous t).comp (continuous_id.sub continuous_const)
  have hl := hc.log (fun x => (k_pos t (x - y)).ne')
  have hp := ((k_periodic t).sub_const y).comp log
  rw [← test_k hl hp t y, ← integral_log_noise]
  simp only [obs, add_sub_cancel_left, zero_add]

theorem integral_k₁ (t y : ℝ) : (∫ x in (0 : ℝ)..1, k₁ t (x - y)) = 0 := by
  have hz : (∫ g : ℝ, -g ∂std) = 0 :=
    (integral_neg (f := fun g : ℝ => g)).trans (by rw [std_id, neg_zero])
  simpa only [one_mul, mul_one, hz] using
    (test_k₁ (F := fun _ => 1) continuous_const (fun _ => rfl) t y).symm

theorem log_line (t x : ℝ) :
    log (line t x) = t + log ((√(2 * π))⁻¹) - (exp t * x)^2 / 2 := by
  rw [line_eq, log_mul (by positivity) (exp_pos _).ne',
    log_mul (exp_pos _).ne' (by positivity), log_exp, log_exp]
  ring

theorem line_le_k (t x : ℝ) : line t x ≤ k t x := by
  have h := (k_summable t x).le_tsum 0 (fun n _ => (line_pos t _).le)
  simpa only [k, Int.cast_zero, add_zero] using h

/-- The unwrapped Gaussian entropy is an upper bound at every real time. -/
theorem noiseH_upper (t : ℝ) :
    t + noiseH t ≤ 1 / 2 - log ((√(2 * π))⁻¹) := by
  let a := t + log ((√(2 * π))⁻¹)
  have hl (g : ℝ) : a - g^2 / 2 ≤ log (k t (obs t 0 g)) := by
    refine le_trans ?_ (log_le_log (line_pos t (obs t 0 g)) (line_le_k t _))
    rw [log_line, obs, zero_add, ← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]
  have hc := (k_continuous t).log (fun x => (k_pos t x).ne')
  have hm := test_mem hc ((k_periodic t).comp log)
    (g := obs t 0) (by unfold obs; fun_prop)
  have hi : Integrable (fun g : ℝ => a - g^2 / 2) std :=
    (integrable_const a).sub (std_mem.integrable_sq.div_const 2)
  have h := integral_mono hi (hm.integrable (by norm_num)) hl
  rw [integral_log_noise, integral_sub (integrable_const a) (std_mem.integrable_sq.div_const 2),
    integral_const, probReal_univ, one_smul, integral_div, std_sq] at h
  dsimp [a] at h
  linarith only [h]

theorem noiseH_growth : ∃ C : ℝ, 0 ≤ C ∧
    ∀ L : ℝ, 0 ≤ L → L + noiseH L - noiseH 0 ≤ C := by
  refine ⟨1 / 2 - log ((√(2 * π))⁻¹) - noiseH 0, ?_, fun L _ => ?_⟩
  · linarith only [noiseH_upper 0]
  · exact sub_le_sub (noiseH_upper L) le_rfl

end EntropySubgroups.Heat
