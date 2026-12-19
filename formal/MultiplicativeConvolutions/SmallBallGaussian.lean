import MultiplicativeConvolutions.ScaledBallCover
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Normed

/-! A mass bound at only one ball radius controls Gaussian smoothing.
The constants depend on the ambient finite cover, not on the law,
center, or radius. -/
noncomputable section
namespace MultiplicativeConvolutions.SmallBallGaussian
open MeasureTheory Metric Set Finset
open MultiplicativeConvolutions.ScaledBallCover
open scoped ENNReal

theorem summable_exp_sq_mul_geom (A : ℝ) (hA : 0≤A) :
    Summable (fun k : ℕ=>Real.exp (-(k:ℝ)^2)*A^k) := by
  let B := max A 1
  let L := Real.log (2*B)
  have hB : 0<B := zero_lt_one.trans_le (le_max_right _ _)
  have hLB : Real.exp L=2*B := Real.exp_log (by positivity)
  have hs : Summable (fun k : ℕ=>Real.exp (L^2/4)*(1/2:ℝ)^k) :=
    (summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1:ℝ)/2<1)).mul_left _
  apply Summable.of_nonneg_of_le (fun k=>mul_nonneg (Real.exp_pos _).le (pow_nonneg hA _)) _ hs
  intro k
  have hX : -(k:ℝ)^2≤L^2/4-(k:ℝ)*L := by nlinarith [sq_nonneg ((k:ℝ)-L/2)]
  calc
    _ ≤ Real.exp (L^2/4-(k:ℝ)*L)*B^k :=
      mul_le_mul (Real.exp_le_exp.mpr hX) (pow_le_pow_left₀ hA (le_max_left _ _) _)
        (pow_nonneg hA _) (Real.exp_pos _).le
    _ = Real.exp (L^2/4)*(1/2:ℝ)^k := by
      rw [sub_eq_add_neg,Real.exp_add,Real.exp_neg,Real.exp_nat_mul,hLB,mul_assoc,←inv_pow,←mul_pow]
      congr 2
      field_simp

theorem succ_cast_le_two_pow (k : ℕ) : (k:ℝ)+1≤(2:ℝ)^k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    push_cast
    rw [pow_succ]
    nlinarith [Nat.cast_nonneg (α:=ℝ) k]

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V]
  [MeasurableSpace V] [OpensMeasurableSpace V]

theorem gaussian_ball_bound :
    ∃ C : ℝ≥0∞,C<⊤ ∧ ∀ (μ : Measure V) {r : ℝ},0<r→∀ {M : ℝ≥0∞},
      (∀ x,μ (ball x r)≤M)→∀ y,
      (∫⁻ z,ENNReal.ofReal (Real.exp (-(dist z y/r)^2)) ∂μ)≤C*M := by
  obtain ⟨F,hF⟩ := scaled_ball_cover V
  let W (k : ℕ) := Real.exp (-(k:ℝ)^2)*(F.card:ℝ)^k
  have hW : Summable W := summable_exp_sq_mul_geom _ (Nat.cast_nonneg _)
  have hW₀ (k : ℕ) : 0≤W k := mul_nonneg (Real.exp_pos _).le (pow_nonneg (Nat.cast_nonneg _) _)
  refine ⟨ENNReal.ofReal (∑' k,W k),ENNReal.ofReal_lt_top,?_⟩
  intro μ r hr M hM y
  let A (k : ℕ) : Set V := ball y (((k:ℝ)+1)*r)
  let g (k : ℕ) (z : V) := (A k).indicator (fun _=>ENNReal.ofReal (Real.exp (-(k:ℝ)^2))) z
  have hg (k : ℕ) : Measurable (g k) := measurable_const.indicator isOpen_ball.measurableSet
  have hPt (z : V) : ENNReal.ofReal (Real.exp (-(dist z y/r)^2))≤∑' k,g k z := by
    let d := dist z y/r
    let k := ⌊d⌋₊
    have hd : 0≤d := div_nonneg dist_nonneg hr.le
    have hk : (k:ℝ)≤d := Nat.floor_le hd
    have hdk : d<(k:ℝ)+1 := Nat.lt_floor_add_one d
    have hz : z∈A k := (div_lt_iff₀ hr).mp hdk
    refine le_trans ?_ (ENNReal.le_tsum k)
    change _ ≤ (A k).indicator (fun _=>ENNReal.ofReal (Real.exp (-(k:ℝ)^2))) z
    rw [Set.indicator_of_mem hz]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by dsimp [d] at hk hd; nlinarith))
  refine (lintegral_mono hPt).trans ?_
  rw [lintegral_tsum (fun k=>(hg k).aemeasurable),ENNReal.ofReal_tsum_of_nonneg hW₀ hW,
    ←ENNReal.tsum_mul_right]
  apply ENNReal.tsum_le_tsum
  intro k
  have hb : μ (A k)≤(F.card:ℝ≥0∞)^k*M := by
    refine (measure_mono (ball_subset_ball (mul_le_mul_of_nonneg_right (succ_cast_le_two_pow k) hr.le))).trans ?_
    exact double_mass_from_cover μ F hF hr hM k y
  change (∫⁻ z,(A k).indicator (fun _=>ENNReal.ofReal (Real.exp (-(k:ℝ)^2))) z ∂μ)≤_
  rw [lintegral_indicator_const isOpen_ball.measurableSet]
  calc
    _ ≤ ENNReal.ofReal (Real.exp (-(k:ℝ)^2))*((F.card:ℝ≥0∞)^k*M) := mul_le_mul_right hb _
    _ = ENNReal.ofReal (W k)*M := by
      simp only [W,ENNReal.ofReal_mul (Real.exp_pos _).le,ENNReal.ofReal_pow (Nat.cast_nonneg _),
        ENNReal.ofReal_natCast,mul_assoc]

end MultiplicativeConvolutions.SmallBallGaussian
