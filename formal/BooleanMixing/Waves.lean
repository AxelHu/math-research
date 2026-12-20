import BooleanMixing.Zeros
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Complex.Trigonometric

noncomputable section
namespace BooleanMixing

open MeasureTheory Complex Set Filter Topology

def oscillation (z : ℂ) (x : ℝ) : ℂ := exp (z * I * x)

def wave (i : ℕ) (x : ℝ) : ℝ := 1 - Real.cos (frequency i * x)

def waveIntegral (i : ℕ) (z : ℂ) : ℂ :=
  ∫ x in (0 : ℝ)..1, oscillation z x * (wave i x : ℂ)

def segment (z : ℂ) : ℂ :=
  ∫ x in (0 : ℝ)..1, oscillation z x

theorem oscillation_continuous (z : ℂ) : Continuous (oscillation z) :=
  (continuous_const.mul Complex.continuous_ofReal).cexp

theorem wave_continuous (i : ℕ) : Continuous (wave i) :=
  continuous_const.sub (Real.continuous_cos.comp (continuous_const.mul continuous_id))

theorem segment_zero : segment 0 = 1 := by
  simp [segment, oscillation, intervalIntegral.integral_const]

theorem segment_ne {z : ℂ} (hz : z ≠ 0) : segment z = prefactor z := by
  have hn := mul_ne_zero hz Complex.I_ne_zero
  have hd (x : ℝ) (_ : x ∈ uIcc (0 : ℝ) 1) :
      HasDerivAt (fun t : ℝ => oscillation z t / (z*I)) (oscillation z x) x := by
    have h := ((hasDerivAt_id' x).ofReal_comp.const_mul (z*I)).cexp.div_const (z*I)
    simpa only [oscillation, ofReal_one, mul_one, mul_div_cancel_right₀ _ hn] using h
  rw [segment, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((oscillation_continuous z).intervalIntegrable 0 1)]
  simp [oscillation, prefactor, sub_div]

theorem node_period (i : ℕ) : exp ((frequency i : ℂ) * I) = 1 := by
  simpa [frequency, mul_assoc] using exp_nat_mul_two_pi_mul_I (i+1)

theorem wave_formula (i : ℕ) (z : ℂ) (x : ℝ) :
    oscillation z x * (wave i x : ℂ) = oscillation z x -
      (oscillation (z + frequency i) x + oscillation (z - frequency i) x) / 2 := by
  rw [wave, ofReal_sub, ofReal_one, ofReal_cos, ofReal_mul, Complex.cos]
  unfold oscillation
  rw [show (z + (frequency i : ℂ))*I*x = z*I*x + (frequency i : ℂ)*x*I by ring,
      show (z - (frequency i : ℂ))*I*x = z*I*x + -((frequency i : ℂ)*x)*I by ring,
      Complex.exp_add, Complex.exp_add]
  ring

theorem wave_integral (i : ℕ) (z : ℂ) :
    waveIntegral i z =
      segment z - (segment (z + frequency i) + segment (z - frequency i)) / 2 := by
  have h0 := (oscillation_continuous z).intervalIntegrable (μ := volume) 0 1
  have h1 := (oscillation_continuous (z + frequency i)).intervalIntegrable (μ := volume) 0 1
  have h2 := (oscillation_continuous (z - frequency i)).intervalIntegrable (μ := volume) 0 1
  unfold waveIntegral segment
  simp only [wave_formula]
  rw [intervalIntegral.integral_sub h0 ((h1.add h2).div_const _),
    ← intervalIntegral.integral_add h1 h2]
  congr 1
  exact intervalIntegral.integral_div (2 : ℂ)
    (fun x => oscillation (z + frequency i) x + oscillation (z - frequency i) x)

theorem wave_regular {z : ℂ} (hz : Regular z) (i : ℕ) :
    waveIntegral i z = prefactor z *
      ((frequency i : ℂ)^2 / ((frequency i : ℂ)^2 - z^2)) := by
  have hp : z + (frequency i : ℂ) ≠ 0 := by
    intro he
    apply hz.2 i
    rw [eq_neg_of_add_eq_zero_left he, neg_sq]
  have hm : z - (frequency i : ℂ) ≠ 0 := by
    intro he
    apply hz.2 i
    rw [sub_eq_zero.mp he]
  have hd := sub_ne_zero.mpr (hz.2 i)
  rw [wave_integral, segment_ne hz.1, segment_ne hp, segment_ne hm]
  unfold prefactor
  rw [add_mul, sub_mul, Complex.exp_add, Complex.exp_sub, node_period, mul_one, div_one]
  field_simp [hp, hm, hd, hz.1, Complex.I_ne_zero]
  ring

end BooleanMixing
