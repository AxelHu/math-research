import SliceOscillations.Spectrum.SpectralIdentity

/-! The modulated averages of a character have a single resonance.
All other frequencies give a bounded geometric numerator. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Spectrum.Geometric

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Atoms

def average (a : ℕ → ℂ) (m : ℕ) := (m:ℂ)⁻¹ * ∑ n ∈ Finset.range m, a n

def read (a : ℕ → ℂ) (z : Torus) :=
  average (fun n => a n * fourier (-(n:ℤ)) z)

theorem powers (z : Torus) (n : ℕ) :
    fourier n z = (fourier 1 z)^n := by
  rw [fourier_apply,natCast_zsmul,AddCircle.toCircle_nsmul,Circle.coe_pow,fourier_one]

theorem zero {z : Torus} (ne : z ≠ 0) :
    Tendsto (average (fun n => fourier n z)) atTop (𝓝 0) := by
  have v : fourier 1 z ≠ 1 := by
    intro h
    apply ne
    apply AddCircle.injective_toCircle Real.two_pi_pos.ne'
    apply Subtype.ext
    rw [AddCircle.toCircle_zero]
    exact (fourier_one.symm.trans h)
  have a : Tendsto (fun m : ℕ => (m:ℝ)⁻¹ * (2 / ‖fourier 1 z - 1‖)) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (2 / ‖fourier 1 z - 1‖)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _) _ a
  intro m
  rw [average,norm_mul,norm_inv,Complex.norm_natCast]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp_rw [powers z]
  rw [geom_sum_eq v,norm_div]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  apply le_trans (norm_sub_le _ _)
  rw [norm_pow,Multiplier.unit,one_pow,norm_one,one_add_one_eq_two]

theorem match_char (i : ℤ) (x z : Torus) (n : ℕ) :
    fourier i (x+n • Rotation.shift) * fourier (-(n:ℤ)) z =
      fourier i x * fourier n (freq i - z) := by
  rw [Multiplier.char,← natCast_zsmul Rotation.shift n,Multiplier.swap,
    sub_eq_add_neg,Multiplier.char,mul_assoc]
  rw [show fourier (-(n:ℤ)) z = fourier n (-z) by
    rw [fourier_apply,fourier_apply,neg_smul,smul_neg]]
  rfl

theorem constant (c : ℂ) : Tendsto (average (fun _ => c)) atTop (𝓝 c) := by
  apply (tendsto_const_nhds (x := c)).congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
  rw [average,Finset.sum_const,Finset.card_range,nsmul_eq_mul,← mul_assoc,
    inv_mul_cancel₀ (by exact_mod_cast hm.ne'),one_mul]

theorem tone (i : ℤ) (x z : Torus) (c : ℂ) :
    Tendsto (read (fun n => c * fourier i (x+n • Rotation.shift)) z) atTop
      (𝓝 (if freq i = z then c * fourier i x else 0)) := by
  have eq : read (fun n => c * fourier i (x+n • Rotation.shift)) z =
      fun m => (c * fourier i x) * average (fun n => fourier n (freq i-z)) m := by
    funext m
    simp only [read,average,mul_assoc,match_char,← Finset.mul_sum]
    ring
  rw [eq]
  split
  · rename_i hz
    rw [hz,sub_self]
    have e (n : ℕ) : fourier n (0 : Torus) = 1 := by
      rw [fourier_apply,smul_zero,AddCircle.toCircle_zero,Circle.coe_one]
    simp_rw [e]
    simpa only [mul_one] using (constant 1).const_mul (c * fourier i x)
  · rename_i hz
    simpa only [mul_zero] using (zero (sub_ne_zero.mpr hz)).const_mul (c * fourier i x)

end SliceOscillations.Spectrum.Geometric
