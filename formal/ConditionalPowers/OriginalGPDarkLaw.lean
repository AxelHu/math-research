import ConditionalPowers.OriginalSharpCarrier
import ConditionalPowers.OriginalSharpScaleBounds
import GaussianPins.Mass
import GaussianPins.Small
import Mathlib.Tactic
noncomputable section
open Function Set Filter Topology Metric MeasureTheory Real
open scoped ENNReal
namespace ConditionalPowers.OriginalGPDarkLaw
open GaussianPins OriginalAhlforsSharp OriginalSharpScaleBounds OriginalSharpCarrier FibreMeasure
def exponent:ℝ:=log 169/log 125
theorem big:1<exponent:=by
  apply (one_lt_div (Real.log_pos (by norm_num : (1:ℝ)<125))).mpr
  exact log_lt_log (by norm_num) (by norm_num)
theorem inverse_power:(125:ℝ)⁻¹^exponent=(169:ℝ)⁻¹:=by
  rw [Real.inv_rpow (by norm_num : (0:ℝ)≤125),Real.rpow_def_of_pos (by norm_num : (0:ℝ)<125)]
  dsimp only [exponent];rw [mul_div_cancel₀ _ (Real.log_pos (by norm_num : (1:ℝ)<125)).ne',exp_log (by norm_num)]
theorem match_power (n:ℕ):(((125:ℝ)⁻¹)^n)^exponent=(169:ℝ)⁻¹^n:=by
  calc
    _=(((125:ℝ)⁻¹)^exponent)^n:=by rw [←Real.rpow_natCast _ n,←Real.rpow_mul (by norm_num),mul_comm (n:ℝ) exponent,Real.rpow_mul (by norm_num),Real.rpow_natCast]
    _=_:=by rw [inverse_power]
set_option maxHeartbeats 700000 in
theorem bounds:Bounds tiny.natural tiny.attractor exponent:=by
  apply from_scales (r:=(125:ℝ)⁻¹) (D:=25) (g:=1/2) _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith [big])
  rintro _ ⟨x,rfl⟩ n b
  let w:=fun i:Fin n=>x i
  have real:(productLaw 169).real (symbolic w)=((169:ℝ)⁻¹)^n:=by rw [Measure.real,mass];simp
  have eq:tiny.natural.real (ball (tiny.code x) b)=(productLaw 169).real (tiny.code ⁻¹' ball (tiny.code x) b):=by
    rw [Measure.real,GaussianPins.System.natural,Measure.map_apply tiny.code_continuous.measurable measurableSet_ball];rfl
  rw [eq,match_power,←real]
  constructor
  · intro lt;refine measureReal_mono ?_ (measure_ne_top _ _)
    intro y hy
    have pref:=tiny.prefix_bound n y x (fun j h=>hy ⟨j,h⟩)
    have D:tiny.diamBound≤25:=by norm_num [GaussianPins.System.diamBound,tiny]
    have cp:(tiny.N^n)⁻¹=(125:ℝ)⁻¹^n:=by rw [inv_pow];rfl
    rw [cp] at pref
    apply mem_ball.mpr
    nlinarith [mul_le_mul_of_nonneg_left D (show 0≤(125:ℝ)⁻¹^n by positivity)]
  · intro le;refine measureReal_mono ?_ (measure_ne_top _ _)
    intro y hy j
    by_contra neq
    have ex:∃ i:ℕ,y i≠x i:=⟨j,neq⟩
    let k:=Nat.find ex
    have kn:k≤n:=le_trans (Nat.find_min' ex neq) j.isLt.le
    have sep:=tiny.gap_after tiny_spaced k y x (fun i hi=>not_not.mp (Nat.find_min ex hi)) (Nat.find_spec ex)
    have mono:(125:ℝ)⁻¹^n≤(125:ℝ)⁻¹^k:=pow_le_pow_of_le_one (by norm_num) (by norm_num) kn
    have e:(tiny.N^k)⁻¹=(125:ℝ)⁻¹^k:=by rw [inv_pow];rfl
    rw [e] at sep
    have h':dist (tiny.code y) (tiny.code x)<b:=hy
    nlinarith
theorem source:1<exponent ∧ exactLocal tiny.natural exponent:=by
  have car:∀ᵐ z ∂tiny.natural,z∈tiny.attractor:=by
    refine (ae_map_iff tiny.code_continuous.measurable.aemeasurable tiny.compact.measurableSet).mpr ?_
    exact ae_of_all _ fun z=>mem_range_self z
  exact ⟨big,(dimensions _ _ car (by linarith [big]) bounds).1⟩
#print axioms bounds
#print axioms source
end ConditionalPowers.OriginalGPDarkLaw
