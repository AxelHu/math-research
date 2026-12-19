import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Operator.NNNorm
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
noncomputable section
open Set Function MeasureTheory Metric Real
open scoped ENNReal
namespace ConditionalPowers.OriginalStarScalar
variable {X Y:Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
/-- A lower norm bound on an actual moving pin differential gives a
unit scalar test on the input. Pointwise Taylor error O(1/M) only
enlarges its original scale by a fixed factor, even off the image. -/
theorem tube_ae (μ:Measure X) (hμ:μ univ≤1) (C α:ℝ) (hα:0≤α)
    (slab:∀ (L:X→L[ℝ]ℝ),‖L‖=1 → ∀ (c r:ℝ),0<r → r≤1 →
      μ {x| |L x-c|≤r}≤ENNReal.ofReal (C*r^α))
    (β E:ℝ) (hβ:0<β) (hE:0≤E) (A:X→L[ℝ]Y) (hA:β≤‖A‖)
    (M:ℝ) (hM:0<M) (a:X) (b:Y) (F:X→Y) (herr:∀ᵐ x ∂μ,‖F x-(b+A (x-a))‖≤E*M⁻¹) (y:Y):
    μ {x|dist (F x) y≤M⁻¹}≤ENNReal.ofReal (((max C 1)*((E+1)/(β/2))^α)*M^(-α)) := by
  have glob (L:X→L[ℝ]ℝ) (hn:‖L‖=1) (c r:ℝ) (hr:0<r):μ {x| |L x-c|≤r}≤ENNReal.ofReal ((max C 1)*r^α):=by
    by_cases hr':r≤1
    · exact (slab L hn c r hr hr').trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left ..) (rpow_nonneg hr.le _)))
    · refine (measure_mono (subset_univ _)).trans (hμ.trans ?_)
      rw [←ENNReal.ofReal_one];apply ENNReal.ofReal_le_ofReal
      exact one_le_mul_of_one_le_of_one_le (le_max_right ..) (Real.one_le_rpow (le_of_not_ge hr') hα)
  obtain ⟨u,hu,hx⟩:=A.exists_lt_apply_of_lt_opNorm ((half_lt_self hβ).trans_le hA)
  obtain ⟨f,hf,hfu⟩:=exists_dual_vector ℝ (A u) (ne_of_gt ((half_pos hβ).trans hx))
  let L:=f.comp A
  have hL:β/2<‖L‖:=by
    calc
      _ < ‖A u‖:=hx
      _ = ‖L u‖:=by change ‖A u‖=‖f (A u)‖;rw [hfu];change ‖A u‖=‖(‖A u‖:ℝ)‖;exact (Real.norm_of_nonneg (norm_nonneg _)).symm
      _ ≤ ‖L‖*‖u‖:=L.le_opNorm _
      _ ≤ ‖L‖*1:=mul_le_mul_of_nonneg_left hu.le (norm_nonneg _)
      _ = ‖L‖:=mul_one _
  let row:=‖L‖⁻¹ • L
  have hp:0<‖L‖:=(half_pos hβ).trans hL
  have hrow:‖row‖=1:=by change ‖‖L‖⁻¹ • L‖=1;exact (norm_smul_of_nonneg (inv_nonneg.mpr hp.le) L).trans (inv_mul_cancel₀ hp.ne')
  let r:=(E+1)/(β/2)*M⁻¹
  have hr:0<r:=mul_pos (div_pos (by linarith) (half_pos hβ)) (inv_pos.mpr hM)
  let c:=‖L‖⁻¹*(f (y-b)+L a)
  refine (measure_mono_ae (t:={x| |row x-c|≤r}) ?_).trans ((glob row hrow c r hr).trans_eq ?_)
  · filter_upwards [herr] with x hx';intro h
    have hdist:‖A (x-a)-(y-b)‖≤(E+1)*M⁻¹:=by
      have e:A (x-a)-(y-b)=(b+A (x-a)-F x)+(F x-y):=by abel
      rw [e]
      have hd:‖F x-y‖≤M⁻¹:=by simpa only [dist_eq_norm] using h
      have hh:‖b+A (x-a)-F x‖≤E*M⁻¹:=by simpa only [norm_sub_rev] using hx'
      exact (norm_add_le _ _).trans ((add_le_add hh hd).trans_eq (by ring))
    have hObs:|L x-(f (y-b)+L a)|≤(E+1)*M⁻¹:=by
      have e:f (A (x-a)-(y-b))=L x-(f (y-b)+L a):=by simp only [L,map_sub,ContinuousLinearMap.comp_apply];ring
      rw [←e,←Real.norm_eq_abs]
      exact (f.le_opNorm _).trans (by rw [hf,one_mul];exact hdist)
    change |‖L‖⁻¹*L x-‖L‖⁻¹*(f (y-b)+L a)|≤r
    rw [←mul_sub,abs_mul,abs_of_pos (inv_pos.mpr hp)]
    calc
      _ ≤ ‖L‖⁻¹*((E+1)*M⁻¹):=mul_le_mul_of_nonneg_left hObs (inv_nonneg.mpr hp.le)
      _ ≤ (β/2)⁻¹*((E+1)*M⁻¹):=mul_le_mul_of_nonneg_right ((inv_le_inv₀ hp (half_pos hβ)).mpr hL.le) (by positivity)
      _ = _:=by dsimp only [r];ring
  · congr 1;dsimp only [r];rw [Real.mul_rpow (div_nonneg (by linarith) (half_pos hβ).le) (inv_nonneg.mpr hM.le),Real.inv_rpow hM.le,←Real.rpow_neg hM.le];ring
#print axioms tube_ae
end ConditionalPowers.OriginalStarScalar
