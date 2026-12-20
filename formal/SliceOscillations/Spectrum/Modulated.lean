import SliceOscillations.Spectrum.Polynomials
import SliceOscillations.Spectrum.Geometric

/-! The same polynomial controls every frequency. There is no
frequency-dependent exceptional set in the empirical approximation. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Spectrum.Modulated

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Averages.Maximal Residual Polynomials Geometric Atoms

theorem bound (a b : ℕ → ℂ) (z : Torus) (m : ℕ) :
    ‖read a z m - read b z m‖ ^ 2 ≤ avg (fun n => ‖a n - b n‖ ^ 2) m := by
  by_cases h : m = 0
  · simp [h,Geometric.read,Geometric.average,avg]
  have pos : 0 < (m:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
  let d := fun n => (a n-b n) * fourier (-(n:ℤ)) z
  have sum : ‖∑ n ∈ Finset.range m, d n‖ ^ 2 ≤
      (m:ℝ) * ∑ n ∈ Finset.range m, ‖a n - b n‖ ^ 2 := by
    apply le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ d) 2)
    have c := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range m) (fun _ => (1:ℝ))
      (fun n => ‖a n-b n‖)
    simpa only [d,norm_mul,Multiplier.unit,mul_one,one_pow,one_mul,Finset.sum_const,
      Finset.card_range,nsmul_eq_mul] using c
  have eq : read a z m - read b z m = (m:ℂ)⁻¹ * ∑ n ∈ Finset.range m, d n := by
    simp only [Geometric.read,Geometric.average,d,sub_mul,Finset.sum_sub_distrib,mul_sub]
  rw [eq,norm_mul,norm_inv,Complex.norm_natCast,mul_pow,avg]
  apply le_trans (mul_le_mul_of_nonneg_left sum (sq_nonneg ((m:ℝ)⁻¹)))
  rw [← mul_assoc,sq,mul_assoc _ _ (m:ℝ),inv_mul_cancel₀ pos.ne',mul_one]

def sampled (x : Torus) (s : Finset ℤ) (n : ℕ) := poly s (x+n • Rotation.shift)

def value (x z : Torus) (s : Finset ℤ) :=
  ∑ i ∈ s, if freq i = z then fourierCoeff width i * fourier i x else 0

theorem polynomial (x z : Torus) (s : Finset ℤ) :
    Tendsto (read (sampled x s) z) atTop (𝓝 (value x z s)) := by
  have h := tendsto_finset_sum (f := fun i =>
    read (fun n => fourierCoeff width i * fourier i (x+n • Rotation.shift)) z)
    s (fun i _ => tone i x z (fourierCoeff width i))
  apply h.congr'
  exact Eventually.of_forall fun m => by
    simp only [Geometric.read,Geometric.average,sampled,Polynomials.point,Finset.sum_mul,← Finset.mul_sum]
    rw [Finset.sum_comm]

theorem resonant (x : Torus) (i : ℤ) :
    ∀ᶠ s in atTop, value x (freq i) s = fourier i x * fourierCoeff width i := by
  filter_upwards [eventually_ge_atTop ({i} : Finset ℤ)] with s h
  rw [value,Finset.sum_eq_single_of_mem i (Finset.singleton_subset_iff.mp h)]
  · rw [if_pos rfl,mul_comm]
  exact fun j _ ne => if_neg (Atoms.injective.ne ne)

theorem other (x z : Torus) (ne : z ∉ range freq) :
    ∀ᶠ s in atTop, value x z s = 0 := by
  exact Eventually.of_forall fun s =>
    Finset.sum_eq_zero fun j _ => if_neg fun h => ne ⟨j,h⟩

end SliceOscillations.Spectrum.Modulated
