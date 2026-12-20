import ConditionalPowers.GPCountCollapse

/-! Address covers at and below the critical exponent. -/

noncomputable section
set_option maxHeartbeats 930000
namespace ConditionalPowers.GPCountHausdorff

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw

open GPBranchCount GPCountBudget GPCountCollapse

theorem critical_scale : (125 : ℝ)^(exponent-1) = 169/125 := by
  have h := OriginalGPDarkLaw.inverse_power
  rw [Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 125),inv_inj] at h
  rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 125),h,Real.rpow_one]

def cost (v : Circle) (y : ℝ) (U : Set ℂ) (a : ℝ) (n : ℕ) :=
  ENNReal.ofReal ((25 : ℝ)^a) *
    ENNReal.ofReal ((count v y U n : ℝ) / ((125 : ℝ)^a)^n)

theorem cost_bound (v : Circle) (y : ℝ) (U : Set ℂ) {a : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    (∑ i : ↥(hit v y U n), ediam (cell i.val) ^ a) ≤ cost v y U a n := by
  refine (Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => ENNReal.rpow_le_rpow (small i.val) ha)).trans_eq ?_
  have hr := rad_pos n
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul,
    ← ENNReal.ofReal_natCast,GPRecurrentDensity.r,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) ha,← ENNReal.ofReal_mul (by positivity),
    Real.mul_rpow (by norm_num) hr.le,radius,scale,Real.inv_rpow (by positivity),
    ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 125),mul_comm (n:ℝ) a,
    Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 125),
    cost,← ENNReal.ofReal_mul (by positivity),GPBranchCount.count,div_eq_mul_inv]
  congr 1
  ring

theorem estimate (v : Circle) (y : ℝ) (U : Set ℂ) {a : ℝ} (ha : 0 ≤ a) :
    hausdorffMeasure a (slice v y ∩ U) ≤ liminf (cost v y U a) atTop := by
  let r (n : ℕ) := ENNReal.ofReal (GPRecurrentDensity.r n)
  have hr : Tendsto r atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal (tendsto_nhdsWithin_iff.mp GPRecurrentDensity.shrinks).1
  let t (n : ℕ) (w : ↥(hit v y U n)) := cell w.val
  refine (hausdorffMeasure_le_liminf_sum a _ r hr t
    (Eventually.of_forall fun _ w => small w.val)
    (Eventually.of_forall (GPBranchCount.cover v y U))).trans ?_
  exact liminf_le_liminf (Eventually.of_forall (cost_bound v y U ha))

/-- A deterministic estimate for an arbitrary slice, without any angular
or scalar exceptional set. -/
theorem critical {v : Circle} {y : ℝ} (zero : liminf (fun n => budget v n y) atTop = 0) :
    hausdorffMeasure (exponent-1) (slice v y) = 0 := by
  have h := estimate v y univ (sub_nonneg.mpr OriginalGPDarkLaw.big.le)
  have eq : cost v y univ (exponent-1) =
      fun n => ENNReal.ofReal ((25:ℝ)^(exponent-1)) * budget v n y := by
    funext n
    rw [cost,critical_scale,budget,real_form]
  rw [inter_univ,eq] at h
  exact le_antisymm (h.trans_eq (scaled zero ((25:ℝ)^(exponent-1)))) bot_le

theorem critical_ae (v : Circle) :
    ∀ᵐ y ∂volume, hausdorffMeasure (exponent-1) (slice v y) = 0 :=
  (collapse v).mono fun _ => critical

/-- An infinite subsequence of cheaper covers would force a smaller
Hausdorff dimension. The open set need not be chosen in advance. -/
theorem lower {v : Circle} {y : ℝ} {U : Set ℂ}
    (dim : dimH (slice v y ∩ U) = ENNReal.ofReal (exponent-1))
    {a : ℝ} (ha : 0 < a) (lt : a < exponent-1) :
    ∀ᶠ n in atTop, ((125 : ℝ)^a)^n < (count v y U n : ℝ) := by
  by_contra! often
  have h := estimate v y U ha.le
  have bound : liminf (cost v y U a) atTop ≤ ENNReal.ofReal ((25 : ℝ)^a) := by
    refine liminf_le_of_frequently_le ?_
    apply often.mono
    intro n hn
    have ratio := (div_le_one (by positivity : 0 < ((125 : ℝ)^a)^n)).mpr hn
    unfold cost
    calc
      _ ≤ ENNReal.ofReal ((25 : ℝ)^a) * ENNReal.ofReal (1 : ℝ) := by gcongr
      _ = _ := by rw [ENNReal.ofReal_one,mul_one]
  have fin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (h.trans bound)
  have m := dimH_le_of_hausdorffMeasure_ne_top (d := ⟨a,ha.le⟩) fin
  rw [dim,← ENNReal.ofReal_coe_nnreal] at m
  exact (ENNReal.ofReal_lt_ofReal_iff (ha.trans lt)).mpr lt |>.not_ge m

end ConditionalPowers.GPCountHausdorff
