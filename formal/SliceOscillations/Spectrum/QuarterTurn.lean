import SliceOscillations.Spectrum.Arithmetic

/-! The quarter-turn acts on the actual 169 digits and hence on the
whole attractor. It forces the observed angular modes to be multiples of four. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Spectrum.QuarterTurn

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Residual
open Real

def quarter : Torus := ((π / 2 : ℝ) : Torus)

theorem order : addOrderOf quarter = 4 := by
  have h : quarter = ((2*π / (4:ℕ) : ℝ) : Torus) := by
    unfold quarter
    congr 1
    norm_num
    ring
  rw [h]
  exact AddCircle.addOrderOf_period_div (by norm_num : 0 < 4)

theorem rotation : (e quarter : ℂ) = Complex.I := by
  rw [quarter,Transfer.Reflection.coe,Circle.coe_exp,Complex.ofReal_div,
    Complex.ofReal_ofNat,Complex.exp_pi_div_two_mul_I]

def turnDigit (a : Letter) : Letter :=
  (GaussianPins.pair 6).symm ((GaussianPins.pair 6 a).2.rev,(GaussianPins.pair 6 a).1)

theorem digit (a : Letter) : tiny.digit (turnDigit a) = Complex.I * tiny.digit a := by
  change grid 6 (turnDigit a) = Complex.I * grid 6 a
  have neg (u : Fin (2*6+1)) : coord (m := 6) u.rev = -coord (m := 6) u := by
    simp only [coord,Fin.val_rev]
    omega
  simp only [grid,turnDigit,Equiv.apply_symm_apply,neg,Int.cast_neg]
  apply Complex.ext <;> simp

theorem code (a : GPWords.Stream) :
    tiny.code (turnDigit ∘ a) = Complex.I * tiny.code a := by
  rw [System.code,System.code,← tsum_mul_left]
  refine tsum_congr fun j => ?_
  rw [Function.comp_apply,digit,mul_left_comm]

theorem maps {z : ℂ} (p : z ∈ tiny.attractor) : Complex.I * z ∈ tiny.attractor := by
  obtain ⟨a,rfl⟩ := p
  exact ⟨turnDigit ∘ a,code a⟩

theorem attractor : (fun z => Complex.I * z) '' tiny.attractor = tiny.attractor := by
  ext z
  constructor
  · rintro ⟨w,p,rfl⟩
    exact maps p
  intro h
  refine ⟨_,maps (maps (maps h)),?_⟩
  simp only [← mul_assoc,Complex.I_mul_I,neg_mul,one_mul,neg_neg]

theorem projection (x : Torus) : N (e (x+quarter)) = N (e x) := by
  change project (e (x+quarter)) '' tiny.attractor = project (e x) '' tiny.attractor
  have eq : project (e (x+quarter)) = project (e x) ∘ (fun z => Complex.I*z) := by
    have q : e (x+quarter) = e x * e quarter := by
      simp only [e,AddCircle.homeomorphCircle_apply,AddCircle.toCircle_add]
    funext z
    rw [Function.comp_apply,project,project,q,Circle.coe_mul,rotation,mul_assoc]
  rw [eq,image_comp,attractor]

theorem period (x : Torus) : width (x+quarter) = width x := by
  rw [width,width,Distribution.Angles.phase,Distribution.Angles.phase,
    Distribution.Angles.len,Distribution.Angles.len,projection]

theorem restriction {j : ℤ} (p : fourierCoeff width j ≠ 0) : (4:ℤ) ∣ j := by
  have h := Multiplier.translate width quarter j
  rw [funext period] at h
  have v : fourier j quarter = 1 := mul_right_cancel₀ p (h.symm.trans (one_mul _).symm)
  have z : j • quarter = 0 := by
    apply AddCircle.injective_toCircle Real.two_pi_pos.ne'
    apply Subtype.ext
    rw [AddCircle.toCircle_zero]
    exact fourier_apply.symm.trans v
  have d : (addOrderOf quarter : ℤ) ∣ j := addOrderOf_dvd_iff_zsmul_eq_zero.mpr z
  rw [order] at d
  exact d

end SliceOscillations.Spectrum.QuarterTurn
