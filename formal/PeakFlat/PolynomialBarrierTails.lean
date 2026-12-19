import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-! Polynomial spatial barrier under the actual random translation
kernel. The Gaussian tail pays for the exceptional translations. -/
noncomputable section
namespace PeakFlat.PolynomialBarrierTails
open MeasureTheory Measure Filter Topology Metric Set

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
variable [MeasurableSpace W] [BorelSpace W]

def weight (k : ℕ) (x : W) : ℝ := ((1+‖x‖)^k)⁻¹

omit [NormedSpace ℝ W] [MeasurableSpace W] [BorelSpace W] in
theorem weight_pos (k : ℕ) (x : W) : 0<weight k x := by
  unfold weight
  positivity

omit [NormedSpace ℝ W] [MeasurableSpace W] [BorelSpace W] in
theorem weight_le_one (k : ℕ) (x : W) : weight k x≤1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀ (show 1≤1+‖x‖ from le_add_of_nonneg_right (norm_nonneg _)))

omit [NormedSpace ℝ W] [MeasurableSpace W] [BorelSpace W] in
theorem weight_continuous (k : ℕ) : Continuous (weight k : W→ℝ) :=
  ((continuous_const.add continuous_norm).pow k).inv₀ (fun x=>pow_ne_zero _ (show (1+‖x‖)≠0 by positivity))

omit [MeasurableSpace W] [BorelSpace W] in
theorem small_shift_weight_le (k : ℕ) {ρ : ℝ} (hρ : 0<ρ)
    (y z : W) (hy : 1≤‖y‖) (hz : ‖z‖≤‖y‖/2) :
    weight k (ρ⁻¹ • (y-z)) ≤ (4*ρ)^k*weight k y := by
  have hNorm : ‖y‖/2≤‖y-z‖ := by linarith only [norm_sub_norm_le y z,hz]
  have hScaled : ‖y‖/2/ρ ≤ ‖ρ⁻¹ • (y-z)‖ := by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hρ.le),←div_eq_inv_mul]
    exact div_le_div_of_nonneg_right hNorm hρ.le
  have hLE : 1+‖y‖≤(4*ρ)*(1+‖ρ⁻¹ • (y-z)‖) := by
    have H := mul_le_mul_of_nonneg_left hScaled (show 0≤4*ρ by positivity)
    have he : (4*ρ)*(‖y‖/2/ρ)=2*‖y‖ := by field_simp; ring
    rw [he] at H
    nlinarith only [H,hy,hρ.le]
  unfold weight
  rw [←one_div,←div_eq_mul_inv]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rw [←mul_pow]
  simpa only [one_mul] using pow_le_pow_left₀ (by positivity : 0≤1+‖y‖) hLE k

theorem average_shift_weight_split (μ : Measure W) [IsProbabilityMeasure μ]
    (k : ℕ) {ρ : ℝ} (hρ : 0<ρ) (y : W) (hy : 1≤‖y‖) :
    (∫ z,weight k (ρ⁻¹ • (y-z)) ∂μ) ≤
      (4*ρ)^k*weight k y + μ.real {z : W | ‖y‖/2<‖z‖} := by
  let m := (4*ρ)^k*weight k y
  let s : Set W := {z : W | ‖y‖/2<‖z‖}
  have hs : MeasurableSet s := measurableSet_lt measurable_const continuous_norm.measurable
  have hI : Integrable (fun z=>weight k (ρ⁻¹ • (y-z))) μ :=
    (integrable_const 1).mono' ((weight_continuous k).comp (by fun_prop)).aestronglyMeasurable
     (ae_of_all _ fun z=>by rw [Real.norm_of_nonneg (weight_pos _ _).le]; exact weight_le_one _ _)
  have hP : Integrable (s.indicator (fun _=>(1:ℝ))) μ := (integrable_const 1).indicator hs
  have hM : 0≤m := mul_nonneg (pow_nonneg (by positivity) _) (weight_pos _ _).le
  have H := integral_mono hI ((integrable_const m).add hP) (g:=fun z=>m+s.indicator (fun _=>(1:ℝ)) z) (fun z=>by
    by_cases hz : z∈s
    · simp only [Set.indicator_of_mem hz]
      exact (weight_le_one _ _).trans (le_add_of_nonneg_left hM)
    · simp only [Set.indicator_of_notMem hz,add_zero]
      exact small_shift_weight_le k hρ y z hy (le_of_not_gt hz))
  rw [integral_add (integrable_const m) hP,integral_const,probReal_univ,one_smul,
    integral_indicator_const 1 hs,smul_eq_mul,mul_one] at H
  exact H

theorem average_shift_weight_le_one (μ : Measure W) [IsProbabilityMeasure μ]
    (k : ℕ) (ρ : ℝ) (y : W) :
    (∫ z,weight k (ρ⁻¹ • (y-z)) ∂μ) ≤ 1 := by
  have hI : Integrable (fun z=>weight k (ρ⁻¹ • (y-z))) μ :=
    (integrable_const 1).mono' ((weight_continuous k).comp (by fun_prop)).aestronglyMeasurable
     (ae_of_all _ fun z=>by rw [Real.norm_of_nonneg (weight_pos _ _).le]; exact weight_le_one _ _)
  simpa only [integral_const,probReal_univ,one_smul] using integral_mono hI
    (integrable_const 1) (fun z=>weight_le_one k (ρ⁻¹ • (y-z)))

omit [NormedAddCommGroup W] [NormedSpace ℝ W] [MeasurableSpace W] [BorelSpace W] in
theorem gaussian_times_polynomial_small (k : ℕ) {c M ε : ℝ}
    (hc : 0<c) (hM : 0≤M) (hε : 0<ε) :
    ∃ R≥1,∀ x≥R,M*Real.exp (-c*x^2)*(1+x)^k ≤ ε := by
  have hT := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k:ℝ) c hc
  simp only [Real.rpow_natCast] at hT
  have hT' := hT.const_mul (M*2^k)
  rw [mul_zero] at hT'
  obtain ⟨R,hR⟩ := (eventually_atTop.mp (hT'.eventually_lt_const hε))
  refine ⟨max 1 R,le_max_left _ _,fun x hx=>?_⟩
  have hx₁ := (le_max_left 1 R).trans hx
  have hx₀ : 0≤x := zero_le_one.trans hx₁
  have hExp : Real.exp (-c*x^2)≤Real.exp (-(c*x)) := by
    have h := mul_le_mul_of_nonneg_right hx₁ hx₀
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_left h hc.le]
  have hPow : (1+x)^k≤(2*x)^k := pow_le_pow_left₀ (by positivity) (by linarith only [hx₁]) _
  calc
    _ ≤ M*Real.exp (-(c*x))*(2*x)^k :=
      mul_le_mul (mul_le_mul_of_nonneg_left hExp hM) hPow (by positivity) (by positivity)
    _ = M*2^k*(x^k*Real.exp (-(c*x))) := by rw [mul_pow]; ring
    _ ≤ ε := by simpa only [neg_mul] using (hR x ((le_max_right (1:ℝ) R).trans hx)).le

theorem uniform_barrier_for_gaussian_shifts {A : Type*} (μ : A→Measure W)
    [∀ i,IsProbabilityMeasure (μ i)] (k d : ℕ) {ρ C c : ℝ}
    (hρ : 0<ρ) (hC : 0≤C) (hc : 0<c)
    (hsmall : (ρ^d)⁻¹*(4*ρ)^k≤1/8)
    (hTail : ∀ i t,0≤t → (μ i).real {z : W | t≤‖z‖} ≤ C*Real.exp (-c*t^2)) :
    ∃ R≥1,∃ B>0,∀ i y,
      ((ρ^d)⁻¹*(∫ z,weight k (ρ⁻¹ • (y-z)) ∂μ i) ≤ B*weight k y) ∧
      (R<‖y‖ → (ρ^d)⁻¹*(∫ z,weight k (ρ⁻¹ • (y-z)) ∂μ i) ≤ weight k y/4) := by
  let b := (ρ^d)⁻¹
  have hb : 0<b := by dsimp only [b]; positivity
  obtain ⟨R,hR,hChoice⟩ := gaussian_times_polynomial_small k (c:=c/4)
    (M:=b*C) (ε:=1/8) (by positivity) (mul_nonneg hb.le hC) (by norm_num)
  let B := b*(1+R)^k+1
  have hB : 0<B := by dsimp only [B]; positivity
  refine ⟨R,hR,B,hB,fun i y=>?_⟩
  have hh : ∀ hy : R<‖y‖,b*(∫ z,weight k (ρ⁻¹ • (y-z)) ∂μ i) ≤ weight k y/4 := by
    intro hy
    have hE : (μ i).real {z : W | ‖y‖/2<‖z‖} ≤ C*Real.exp (-(c/4)*‖y‖^2) := by
      refine (measureReal_mono (fun z hz=>show ‖y‖/2≤‖z‖ from hz.le)).trans ?_
      have H := hTail i (‖y‖/2) (by positivity)
      rwa [show -c*(‖y‖/2)^2=-(c/4)*‖y‖^2 by ring] at H
    have h2 : b*(C*Real.exp (-(c/4)*‖y‖^2))≤(1/8)*weight k y := by
      unfold weight
      rw [←div_eq_mul_inv]
      exact (le_div_iff₀ (by positivity)).mpr (by
        rw [←mul_assoc]
        exact hChoice _ hy.le)
    have h1 := average_shift_weight_split (μ i) k hρ y (hR.trans hy.le)
    have hS : b*(4*ρ)^k*weight k y≤(1/8)*weight k y :=
      mul_le_mul_of_nonneg_right hsmall (weight_pos k y).le
    linarith only [mul_le_mul_of_nonneg_left h1 hb.le,mul_le_mul_of_nonneg_left hE hb.le,hS,h2]
  refine ⟨?_,hh⟩
  by_cases hy : R<‖y‖
  · have hB' : 1/4≤B := by dsimp only [B]; nlinarith only [mul_nonneg hb.le (show 0≤(1+R)^k by positivity)]
    exact (hh hy).trans (by
      simpa only [div_eq_mul_inv,mul_comm,one_mul] using mul_le_mul_of_nonneg_right hB' (weight_pos k y).le)
  · have hBe : b≤B*weight k y := by
      unfold weight
      rw [←div_eq_mul_inv]
      apply (le_div_iff₀ (by positivity : 0<(1+‖y‖)^k)).mpr
      exact (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (by linarith only [le_of_not_gt hy]) _) hb.le).trans
        (le_add_of_nonneg_right zero_le_one)
    exact (mul_le_mul_of_nonneg_left (average_shift_weight_le_one (μ i) k ρ y) hb.le).trans
      (by rwa [mul_one])

/-- Take the contraction small enough that the ordinary translations
give at most one eighth of the old barrier weight. -/
theorem exists_barrier_contraction {d k : ℕ} (hdk : d<k) {a : ℝ} (ha : 0<a) :
    ∃ ρ,0<ρ ∧ ρ<a ∧ ρ<1 ∧ (ρ^d)⁻¹*(4*ρ)^k≤1/8 := by
  let t : ℝ := 1/(8*4^k)
  have ht : 0<t := by dsimp only [t]; positivity
  let ρ := min (min (a/2) (1/2)) t
  have hρ : 0<ρ := lt_min (lt_min (by positivity) (by norm_num)) ht
  have hρ₁ : ρ<1 := ((min_le_left _ _).trans (min_le_right (a/2) (1/2))).trans_lt (by norm_num)
  have hρa : ρ<a := ((min_le_left _ _).trans (min_le_left (a/2) (1/2))).trans_lt (by linarith)
  have hρt : ρ≤t := min_le_right _ _
  refine ⟨ρ,hρ,hρa,hρ₁,?_⟩
  have hk : k=d+(k-d) := (Nat.add_sub_of_le hdk.le).symm
  have hpow : ρ^k=ρ^d*ρ^(k-d) :=
    (congrArg (fun j : ℕ=>ρ^j) hk).trans (pow_add _ _ _)
  calc
    _ = 4^k * ρ^(k-d) := by rw [mul_pow,hpow]; field_simp
    _ ≤ 4^k*ρ := mul_le_mul_of_nonneg_left
      (by simpa only [pow_one] using pow_le_pow_of_le_one hρ.le hρ₁.le (show 1≤k-d by omega)) (by positivity)
    _ ≤ 4^k*t := mul_le_mul_of_nonneg_left hρt (by positivity)
    _ = _ := by dsimp only [t]; field_simp

omit [NormedSpace ℝ W] [BorelSpace W] in
/-- The start of the actual small-ball iteration: the probability of
a unit ball about any center is bounded by the same polynomial weight. -/
theorem unit_ball_upper_by_weight {A : Type*} (μ : A→Measure W)
    [∀ i,IsProbabilityMeasure (μ i)] (k : ℕ) {C c : ℝ} (hC : 0≤C) (hc : 0<c)
    (hTail : ∀ i t,0≤t → (μ i).real {z : W | t≤‖z‖} ≤ C*Real.exp (-c*t^2)) :
    ∃ B>0,∀ i y,(μ i).real (closedBall y 1)≤B*weight k y := by
  obtain ⟨R,hR,hR'⟩ := gaussian_times_polynomial_small k (M:=C) (c:=c/4)
    (ε:=1) (by positivity) hC zero_lt_one
  let S := max 2 R
  let B := (1+S)^k
  have hS : 0≤S := zero_le_two.trans (le_max_left _ _)
  have hB : 1≤B := one_le_pow₀ (le_add_of_nonneg_right hS)
  refine ⟨B,zero_lt_one.trans_le hB,fun i y=>?_⟩
  by_cases hy : S≤‖y‖
  · have hTwo : 2≤‖y‖ := (le_max_left _ _).trans hy
    have hSub : closedBall y 1 ⊆ {z : W | ‖y‖/2≤‖z‖} := by
      intro z hz
      rw [mem_closedBall,dist_eq_norm] at hz
      exact show ‖y‖/2≤‖z‖ from by
        linarith only [norm_sub_norm_le y z,norm_sub_rev y z,hTwo,hz]
    refine (measureReal_mono hSub).trans ((hTail i (‖y‖/2) (by positivity)).trans ?_)
    rw [show -c*(‖y‖/2)^2=-(c/4)*‖y‖^2 by ring]
    have hR₀ : R≤‖y‖ := (le_max_right 2 R).trans hy
    unfold weight
    rw [←div_eq_mul_inv]
    exact (le_div_iff₀ (by positivity)).mpr ((hR' _ hR₀).trans hB)
  · have hh : (μ i).real (closedBall y 1)≤1 := by
      simpa only [probReal_univ] using measureReal_mono (μ:=μ i) (subset_univ (closedBall y 1))
    refine hh.trans ?_
    unfold weight
    rw [←div_eq_mul_inv]
    exact (le_div_iff₀ (by positivity)).mpr (by
      simpa only [one_mul] using pow_le_pow_left₀ (by positivity : 0≤1+‖y‖) (by linarith only [le_of_not_ge hy] : 1+‖y‖≤1+S) k)

#print axioms uniform_barrier_for_gaussian_shifts
#print axioms unit_ball_upper_by_weight
#print axioms exists_barrier_contraction
end PeakFlat.PolynomialBarrierTails
