import PeakCoeff.TernarySpectrum
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! Absolute Fourier expansion of exp(2 t cos x) with strictly positive
coefficients.  Group the two Taylor indices by their difference. -/

noncomputable section
namespace PeakCoeff
open Complex

def taylorWeight (t : ℝ) (n : ℕ) := t^n / (n.factorial : ℝ)
def pairWeight (t : ℝ) (k : ℕ × ℕ) := taylorWeight t k.1 * taylorWeight t k.2
def indexDiff (k : ℕ × ℕ) : ℤ := (k.1:ℤ) - k.2
def cosineCoeff (t : ℝ) (j : ℤ) : ℝ :=
  ∑' k : indexDiff ⁻¹' {j}, pairWeight t k.val
def wave (j : ℤ) (x : ℝ) : ℂ := Complex.exp (j * (x:ℂ) * Complex.I)

theorem wave_norm (j : ℤ) (x : ℝ) : ‖wave j x‖ = 1 := by
  simpa only [wave,Complex.ofReal_mul,Complex.ofReal_intCast] using
    Complex.norm_exp_ofReal_mul_I ((j:ℝ)*x)

theorem pairWeight_pos {t : ℝ} (ht : 0 < t) (k : ℕ × ℕ) : 0 < pairWeight t k := by
  unfold pairWeight taylorWeight
  positivity

theorem taylorWeight_sum (t : ℝ) : HasSum (taylorWeight t) (Real.exp t) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp t

theorem pairWeight_sum {t : ℝ} (ht : 0 < t) :
    HasSum (pairWeight t) (Real.exp t * Real.exp t) := by
  have h := taylorWeight_sum t
  have hp : 0 ≤ taylorWeight t := by
    intro i
    change 0 ≤ t^i / (i.factorial : ℝ)
    positivity
  exact h.mul h (h.summable.mul_of_nonneg h.summable hp hp)

theorem cosineCoeff_summable {t : ℝ} (ht : 0 < t) : Summable (cosineCoeff t) :=
  ((pairWeight_sum ht).tsum_fiberwise indexDiff).summable

theorem cosineCoeff_term {t : ℝ} (ht : 0 < t) (k : ℕ × ℕ) :
    pairWeight t k ≤ cosineCoeff t (indexDiff k) := by
  let i : indexDiff ⁻¹' {indexDiff k} := ⟨k, rfl⟩
  exact ((pairWeight_sum ht).summable.subtype (indexDiff ⁻¹' {indexDiff k})).le_tsum i
    (fun _ _ => (pairWeight_pos ht _).le)

theorem cosineCoeff_pos {t : ℝ} (ht : 0 < t) (j : ℤ) : 0 < cosineCoeff t j := by
  let k := (j.toNat,(-j).toNat)
  have hj : indexDiff k = j := by
    dsimp [indexDiff, k]
    omega
  simpa only [hj] using lt_of_lt_of_le (pairWeight_pos ht k) (cosineCoeff_term ht k)

theorem cosineCoeff_zero {t : ℝ} (ht : 0 < t) : 1 ≤ cosineCoeff t 0 := by
  simpa [indexDiff, pairWeight, taylorWeight] using cosineCoeff_term ht (0,0)

theorem complex_taylor (t x : ℝ) :
    HasSum (fun n : ℕ => (taylorWeight t n : ℂ) * wave n x)
      (Complex.exp (t * Complex.exp (x * Complex.I))) := by
  have h := NormedSpace.expSeries_div_hasSum_exp ((t:ℂ) * Complex.exp (x * Complex.I))
  rw [← Complex.exp_eq_exp_ℂ] at h
  refine h.congr_fun (fun n => ?_)
  simp only [mul_pow, ← Complex.exp_nat_mul, wave, taylorWeight, Complex.ofReal_div,
    Complex.ofReal_pow, Complex.ofReal_natCast, Int.cast_natCast, mul_assoc]
  ring

theorem complex_taylor_norm {t : ℝ} (ht : 0 < t) (x : ℝ) :
    Summable (fun n : ℕ => ‖(taylorWeight t n : ℂ) * wave n x‖) := by
  refine (taylorWeight_sum t).summable.congr (fun i => ?_)
  have hp : 0 < taylorWeight t i := by unfold taylorWeight; positivity
  rw [norm_mul, wave_norm, mul_one, Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]

theorem cosine_expansion {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasSum (fun j : ℤ => (cosineCoeff t j : ℂ) * wave j x)
      (Real.exp (2*t*Real.cos x) : ℂ) := by
  have h := (complex_taylor t x).mul (complex_taylor t (-x))
    (summable_mul_of_summable_norm
      (f:=fun n : ℕ => (taylorWeight t n : ℂ) * wave n x)
      (g:=fun n : ℕ => (taylorWeight t n : ℂ) * wave n (-x))
      (complex_taylor_norm ht x) (complex_taylor_norm ht (-x)))
  have he : Complex.exp (t * Complex.exp (x * Complex.I)) *
      Complex.exp (t * Complex.exp ((-x:ℝ) * Complex.I)) =
      (Real.exp (2*t*Real.cos x) : ℂ) := by
    rw [← Complex.exp_add,Complex.ofReal_exp]
    congr 1
    simp only [Complex.ofReal_mul,Complex.ofReal_cos,Complex.ofReal_ofNat,Complex.ofReal_neg,
      Complex.cos,neg_mul]
    ring
  rw [he] at h
  refine (h.tsum_fiberwise indexDiff).congr_fun (fun j => ?_)
  unfold cosineCoeff
  rw [Complex.ofReal_tsum, ← tsum_mul_right]
  refine tsum_congr (fun k => ?_)
  have hk : (k.val.1:ℤ)-k.val.2 = j := k.property
  simp only [pairWeight, Complex.ofReal_mul,wave,← hk, Int.cast_sub, Int.cast_natCast,
    Complex.ofReal_neg]
  rw [mul_mul_mul_comm, ← Complex.exp_add]
  congr 2
  ring

end PeakCoeff
