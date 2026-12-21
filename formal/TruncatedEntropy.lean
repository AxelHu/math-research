import TruncatedEntropy.Lower
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Probability.Distributions.Gamma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Real Finset MeasureTheory Set

/-!
# Truncated entropy and the number of test heights, upper estimate

The logarithmic height lists and the set of active labels are finite.
The same profile applies to every row of the model. We prove a general
shift estimate, then verify its one-sided tail and two kernel moments
for the logarithm of a Gamma variable of shape u and rate one.
-/

noncomputable section
namespace TruncatedEntropy

variable {ι : Type*} [Fintype ι]

def kernel (u x : ℝ) : ℝ := exp (-u * |x|)

lemma kernel_pos (u x : ℝ) : 0 < kernel u x := exp_pos _

lemma kernel_le_one {u : ℝ} (hu : 0 ≤ u) (x : ℝ) : kernel u x ≤ 1 :=
  exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu) (abs_nonneg _))

lemma kernel_shift {u : ℝ} (hu : 0 ≤ u) (x h : ℝ) :
    kernel u x * kernel u h ≤ kernel u (x - h) := by
  unfold kernel
  rw [← exp_add, ← mul_add]
  exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left (abs_sub x h) (neg_nonpos.mpr hu))

lemma kernel_continuous (u : ℝ) : Continuous (kernel u) := by
  unfold kernel
  fun_prop

/-- Repeated differences are charged only once. -/
def differences (A B : Finset ℝ) : Finset ℝ :=
  (A ×ˢ B).image fun t => t.1 - t.2

theorem difference_count {A B : Finset ℝ} {m : ℕ} (hA : A.card ≤ m) (hB : B.card ≤ m) :
    (differences A B).card ≤ m ^ 2 := by
  unfold differences
  exact card_image_le.trans (by rw [card_product, sq]; exact Nat.mul_le_mul hA hB)

lemma mem_differences {A B : Finset ℝ} {a b : ℝ} (ha : a ∈ A) (hb : b ∈ B) :
    a - b ∈ differences A B :=
  Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩

/-- A maximum over the empty set is defined to be zero. -/
def peak (u : ℝ) (S : Finset ℝ) (x : ℝ) : ℝ :=
  if h : S.Nonempty then S.sup' h (fun a => kernel u (x + a)) else 0

lemma le_peak (u x : ℝ) {a : ℝ} {S : Finset ℝ} (ha : a ∈ S) :
    kernel u (x + a) ≤ peak u S x := by
  unfold peak
  rw [dif_pos (show S.Nonempty from ⟨a, ha⟩)]
  exact Finset.le_sup' (fun t => kernel u (x + t)) ha

lemma peak_nonneg (u x : ℝ) (S : Finset ℝ) : 0 ≤ peak u S x := by
  by_cases h : S.Nonempty
  · obtain ⟨a, ha⟩ := h
    exact (kernel_pos _ _).le.trans (le_peak u x ha)
  · simp [peak, h]

lemma peak_le_one {u : ℝ} (hu : 0 ≤ u) (S : Finset ℝ) (x : ℝ) : peak u S x ≤ 1 := by
  unfold peak
  split
  · exact Finset.sup'_le _ _ fun _ _ => kernel_le_one hu _
  · exact zero_le_one

lemma peak_le_sum (u x : ℝ) (S : Finset ℝ) :
    peak u S x ≤ ∑ a ∈ S, kernel u (x + a) := by
  unfold peak
  split
  · exact Finset.sup'_le _ _ fun a ha =>
      Finset.single_le_sum (f := fun b => kernel u (x + b))
        (fun _ _ => (kernel_pos _ _).le) ha
  · exact Finset.sum_nonneg fun _ _ => (kernel_pos _ _).le

lemma peak_continuous (u : ℝ) (S : Finset ℝ) : Continuous (peak u S) := by
  unfold peak
  by_cases h : S.Nonempty
  · simp only [dif_pos h]
    exact Continuous.finset_sup'_apply (f := fun a x => kernel u (x + a)) h
      fun _ _ => (kernel_continuous u).comp (continuous_id.add continuous_const)
  · simp only [dif_neg h]
    exact continuous_const

lemma peak_shift {u : ℝ} (hu : 0 ≤ u) (S : Finset ℝ) (x h : ℝ) :
    peak u S x * kernel u h ≤ peak u S (x - h) := by
  by_cases hs : S.Nonempty
  · obtain ⟨a, ha, he⟩ := Finset.exists_mem_eq_sup' hs (fun a => kernel u (x + a))
    have eq : peak u S x = kernel u (x + a) := by simpa only [peak, dif_pos hs] using he
    rw [eq]
    apply (kernel_shift hu (x + a) h).trans
    rw [show x + a - h = x - h + a by ring]
    exact le_peak u _ ha
  · simp [peak, hs]

/-- At argument v - L this is the correction b_i(v) in Section 2. -/
def response (u : ℝ) (w : ι → ℝ) (D : ι → Finset ℝ) (i : ι) (x : ℝ) : ℝ :=
  ∑ j, w j * peak u (differences (D i) (D j)) x

variable {u L α ρ p : ℝ} {w : ι → ℝ} {D : ι → Finset ℝ}

lemma response_nonneg (u : ℝ) (hw : ∀ i, 0 ≤ w i) (D : ι → Finset ℝ) (i : ι) (x : ℝ) :
    0 ≤ response u w D i x :=
  sum_nonneg fun j _ => mul_nonneg (hw j) (peak_nonneg _ _ _)

lemma response_le_one (hu : 0 ≤ u) (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (D : ι → Finset ℝ) (i : ι) (x : ℝ) : response u w D i x ≤ 1 := by
  apply le_trans _ hw1.le
  exact sum_le_sum fun j _ => mul_le_of_le_one_right (hw j) (peak_le_one hu _ _)

lemma response_continuous (u : ℝ) (w : ι → ℝ) (D : ι → Finset ℝ) (i : ι) :
    Continuous (response u w D i) :=
  continuous_finset_sum _ fun _ _ => continuous_const.mul (peak_continuous _ _)

theorem response_shift (hu : 0 ≤ u) (hw : ∀ i, 0 ≤ w i)
    (D : ι → Finset ℝ) (i : ι) (x h : ℝ) :
    response u w D i x * kernel u h ≤ response u w D i (x - h) := by
  unfold response
  rw [Finset.sum_mul]
  refine sum_le_sum fun j _ => ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (peak_shift hu _ _ _) (hw j)

/-- An active component with log height a_i has share w_i exp(a_i - z),
where z is the log of the weighted row sum. -/
def omitted (S : Finset ι) (w a : ι → ℝ) (z L : ℝ) : ℝ :=
  ∑ j ∈ S, if L < z - a j then w j * exp (a j - z) else 0

/-- Every active label can recover the entire missing share from its own
list of possible height differences, including when other labels are inactive. -/
theorem omitted_le_response (hu : u ≤ 1) (hw : ∀ i, 0 ≤ w i)
    {S : Finset ι} {a : ι → ℝ} (ha : ∀ i ∈ S, a i ∈ D i)
    (z L : ℝ) {i : ι} (hi : i ∈ S) :
    omitted S w a z L ≤ exp (-L) * response u w D i (z - a i - L) := by
  unfold omitted response
  rw [Finset.mul_sum]
  refine le_trans ?_ (Finset.sum_le_univ_sum_of_nonneg
    (s := S) (f := fun j => exp (-L) * (w j * peak u (differences (D i) (D j)) (z - a i - L)))
    (fun j => mul_nonneg (exp_pos _).le (mul_nonneg (hw j) (peak_nonneg _ _ _))))
  refine sum_le_sum fun j hj => ?_
  split
  next h =>
    have hk : exp (a j - z) ≤ exp (-L) * kernel u (z - a j - L) := by
      unfold kernel
      rw [← exp_add, abs_of_pos (sub_pos.mpr h)]
      exact exp_le_exp.mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr h.le)])
    have hp := le_peak u (z - a i - L) (mem_differences (ha i hi) (ha j hj))
    rw [show z - a i - L + (a i - a j) = z - a j - L by ring] at hp
    rw [mul_left_comm (exp (-L))]
    exact mul_le_mul_of_nonneg_left (hk.trans (mul_le_mul_of_nonneg_left hp (exp_pos _).le)) (hw j)
  next => exact mul_nonneg (exp_pos _).le (mul_nonneg (hw _) (peak_nonneg _ _ _))

def gate (L v : ℝ) : ℝ := if v ≤ L then 1 else 0

def profile (u L α ρ : ℝ) (w : ι → ℝ) (D : ι → Finset ℝ) (i : ι) (v : ℝ) : ℝ :=
  gate L v + α * kernel u (v - L) +
    ρ * exp (-L) * (gate L v * response u w D i (v - L))

lemma gate_nonneg (L v : ℝ) : 0 ≤ gate L v := by unfold gate; split <;> norm_num
lemma gate_le (L v : ℝ) : gate L v ≤ 1 := by unfold gate; split <;> norm_num

lemma gate_measurable (L : ℝ) : Measurable (gate L) :=
  Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const measurable_const

lemma profile_measurable (u L α ρ : ℝ) (w : ι → ℝ) (D : ι → Finset ℝ) (i : ι) :
    Measurable (profile u L α ρ w D i) := by
  have kg := (kernel_continuous u).measurable.comp (measurable_id.sub (measurable_const (a := L)))
  have bg := (response_continuous u w D i).measurable.comp
    (measurable_id.sub (measurable_const (a := L)))
  exact ((gate_measurable L).add (measurable_const.mul kg)).add
    (measurable_const.mul ((gate_measurable L).mul bg))

lemma profile_nonneg (hα : 0 ≤ α) (hρ : 0 ≤ ρ) (hw : ∀ i, 0 ≤ w i)
    (u L : ℝ) (D : ι → Finset ℝ) (i : ι) (v : ℝ) :
    0 ≤ profile u L α ρ w D i v :=
  add_nonneg (add_nonneg (gate_nonneg _ _) (mul_nonneg hα (kernel_pos _ _).le))
    (mul_nonneg (mul_nonneg hρ (exp_pos _).le)
      (mul_nonneg (gate_nonneg _ _) (response_nonneg _ hw _ _ _)))

lemma profile_le (hu : 0 ≤ u) (hL : 0 ≤ L) (hα : 0 ≤ α) (hρ : 0 ≤ ρ)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (D : ι → Finset ℝ) (i : ι) (v : ℝ) :
    profile u L α ρ w D i v ≤ 1 + α + ρ := by
  have hb : gate L v * response u w D i (v - L) ≤ 1 :=
    (mul_le_of_le_one_right (gate_nonneg _ _) (response_le_one hu hw hw1 _ _ _)).trans
      (gate_le _ _)
  exact add_le_add (add_le_add (gate_le _ _) (mul_le_of_le_one_right hα (kernel_le_one hu _)))
    ((mul_le_of_le_one_right (mul_nonneg hρ (exp_pos _).le) hb).trans
      (mul_le_of_le_one_right hρ (exp_le_one_iff.mpr (neg_nonpos.mpr hL))))

section Shift

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

lemma shifted_integrable (μ : Measure ℝ) [IsProbabilityMeasure μ] (hu : 0 ≤ u)
    (hL : 0 ≤ L) (hα : 0 ≤ α) (hρ : 0 ≤ ρ)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (D : ι → Finset ℝ) (i : ι) (v : ℝ) :
    Integrable (fun x => profile u L α ρ w D i (v - x)) μ := by
  refine (integrable_const (1 + α + ρ)).mono'
    ((profile_measurable u L α ρ w D i).comp
      (measurable_const.sub measurable_id)).aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (profile_nonneg hα hρ hw _ _ _ _ _)]
    exact profile_le hu hL hα hρ hw hw1 _ _ _

/-- For a retained site, the last term need only be integrated over nonnegative shifts. -/
theorem retained_average (hu : 0 ≤ u) (hL : 0 ≤ L) (hα : 0 ≤ α) (hρ : 0 ≤ ρ)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (tail : ∀ y : ℝ, y ≤ 0 → μ.real (Iio y) ≤ α * (∫ x, kernel u x ∂μ) * exp (u * y))
    (mass : 2 ≤ ρ * (∫ x in Ici 0, kernel u x ∂μ))
    (D : ι → Finset ℝ) (i : ι) {v : ℝ} (hv : v ≤ L) :
    1 + 2 * (exp (-L) * response u w D i (v - L)) ≤
      ∫ x, profile u L α ρ w D i (v - x) ∂μ := by
  let y := v - L
  let a := α * kernel u y
  let b := ρ * exp (-L) * response u w D i y
  have hy : y ≤ 0 := sub_nonpos.mpr hv
  have hk : Integrable (kernel u) μ := by
    refine (integrable_const (1 : ℝ)).mono' (kernel_continuous u).aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_pos (kernel_pos _ _)]
      exact kernel_le_one hu x
  have h1 := (integrable_const (μ := μ) (1 : ℝ)).indicator (measurableSet_Ici (a := y))
  have h2 := hk.const_mul a
  have h3 := (hk.indicator (measurableSet_Ici (a := 0))).const_mul b
  refine le_trans (b := ∫ x, ((Ici y).indicator (fun _ => (1 : ℝ)) x + a * kernel u x) +
    b * (Set.Ici (0 : ℝ)).indicator (kernel u) x ∂μ) ?_ ?_
  · rw [integral_add (f := fun x => (Set.Ici y).indicator (fun _ => (1 : ℝ)) x +
          a * kernel u x) (h1.add h2) h3, integral_add h1 h2,
        integral_indicator measurableSet_Ici, setIntegral_const, smul_eq_mul, mul_one,
        integral_const_mul, integral_const_mul, integral_indicator measurableSet_Ici]
    have htail : 1 ≤ μ.real (Ici y) + a * (∫ x, kernel u x ∂μ) := by
      have heq : μ.real (Ici y) = 1 - μ.real (Iio y) := by
        rw [← compl_Iio, measureReal_compl measurableSet_Iio, probReal_univ]
      have he : kernel u y = exp (u * y) := by
        rw [kernel, abs_of_nonpos hy, neg_mul_neg]
      dsimp [a]
      rw [he, heq]
      linarith [tail y hy]
    refine add_le_add htail ?_
    have h := mul_le_mul_of_nonneg_right mass
      (mul_nonneg (exp_pos (-L)).le (response_nonneg u hw D i y))
    change 2 * (exp (-L) * response u w D i y) ≤
      ρ * exp (-L) * response u w D i y * _
    linarith
  · refine integral_mono ((h1.add h2).add h3)
      (shifted_integrable μ hu hL hα hρ hw hw1 D i v) (fun x => ?_)
    have hg : (Ici y).indicator (fun _ => (1 : ℝ)) x = gate L (v - x) := by
      simp only [indicator, Set.mem_Ici, gate, y, sub_le_comm]
    have he : v - x - L = y - x := sub_right_comm _ _ _
    unfold profile
    rw [hg, he]
    refine add_le_add (add_le_add le_rfl ?_) ?_
    · dsimp [a]
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (kernel_shift hu y x) hα
    · by_cases hx : 0 ≤ x
      · rw [indicator_of_mem (show x ∈ Ici (0 : ℝ) from hx),
            show gate L (v - x) = 1 from if_pos (by linarith : v - x ≤ L), one_mul]
        dsimp [b]
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (response_shift hu hw D i y x)
          (mul_nonneg hρ (exp_pos _).le)
      · rw [indicator_of_notMem (show x ∉ Ici (0 : ℝ) from hx), mul_zero]
        exact mul_nonneg (mul_nonneg hρ (exp_pos _).le)
          (mul_nonneg (gate_nonneg _ _) (response_nonneg u hw D i _))

omit [Fintype ι] in
/-- The logarithmic sum of the active row is exactly the normalizer for the shares. -/
lemma sum_shares {S : Finset ι} {a : ι → ℝ}
    (hs : 0 < ∑ i ∈ S, w i * exp (a i)) :
    let z := log (∑ i ∈ S, w i * exp (a i))
    ∑ i ∈ S, w i * exp (a i - z) = 1 := by
  dsimp only
  simp_rw [Real.exp_sub, Real.exp_log hs, ← mul_div_assoc]
  rw [← Finset.sum_div, div_self hs.ne']

/-- The whole compensation condition for one actual row, with its log
sum computed from the weights and the chosen active heights. -/
theorem row_compensation (hu : 0 ≤ u) (hu1 : u ≤ 1)
    (hL : 0 ≤ L) (hcut : exp (-L) ≤ 1 / 2) (hα : 0 ≤ α) (hρ : 0 ≤ ρ)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (tail : ∀ y : ℝ, y ≤ 0 → μ.real (Iio y) ≤ α * (∫ x, kernel u x ∂μ) * exp (u * y))
    (mass : 2 ≤ ρ * (∫ x in Ici 0, kernel u x ∂μ))
    {S : Finset ι} {a : ι → ℝ} (ha : ∀ i ∈ S, a i ∈ D i)
    (hs : 0 < ∑ i ∈ S, w i * exp (a i)) :
    let z := log (∑ i ∈ S, w i * exp (a i))
    1 ≤ ∑ i ∈ S, w i * exp (a i - z) *
      (∫ x, profile u L α ρ w D i (z - a i - x) ∂μ) := by
  let z := log (∑ i ∈ S, w i * exp (a i))
  let δ := omitted S w a z L
  have hδ : 0 ≤ δ := by
    refine Finset.sum_nonneg fun i _ => ?_
    split
    · exact mul_nonneg (hw i) (exp_pos _).le
    · exact le_rfl
  have hhalf : δ ≤ 1 / 2 := by
    obtain ⟨i, hi⟩ : S.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty.mp h, sum_empty] at hs
      exact lt_irrefl _ hs
    exact (omitted_le_response hu1 hw ha z L hi).trans
      ((mul_le_of_le_one_right (exp_pos _).le (response_le_one hu hw hw1 _ _ _)).trans hcut)
  have hgain : 1 ≤ (1 - δ) * (1 + 2 * δ) := by
    nlinarith [mul_nonneg hδ (sub_nonneg.mpr hhalf)]
  apply hgain.trans
  have hsum : ∑ i ∈ S, w i * exp (a i - z) = 1 := sum_shares hs
  calc
    (1 - δ) * (1 + 2 * δ) =
        ∑ i ∈ S, (w i * exp (a i - z) -
          (if L < z - a i then w i * exp (a i - z) else 0)) * (1 + 2 * δ) := by
            rw [← Finset.sum_mul, Finset.sum_sub_distrib, hsum]
            rfl
    _ ≤ _ := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hr : 0 ≤ w i * exp (a i - z) := mul_nonneg (hw i) (exp_pos _).le
      split
      next h =>
        rw [sub_self, zero_mul]
        exact mul_nonneg hr (integral_nonneg fun _ => profile_nonneg hα hρ hw _ _ _ _ _)
      next h =>
        rw [sub_zero]
        apply mul_le_mul_of_nonneg_left _ hr
        have hrec := omitted_le_response hu1 hw ha z L hi
        exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hrec (by norm_num : (0 : ℝ) ≤ 2))).trans
          (retained_average hu hL hα hρ hw hw1 tail mass D i (le_of_not_gt h))

end Shift

section Integrals

private lemma compare_integral {f g : ℝ → ℝ} (hf : Measurable f) (h0 : ∀ x, 0 ≤ f x)
    (hg : Integrable g) (h : ∀ x, f x ≤ g x) :
    Integrable f ∧ (∫ x, f x) ≤ ∫ x, g x := by
  have hfi : Integrable f := hg.mono' hf.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (h0 x)]
      exact h x)
  exact ⟨hfi, integral_mono hfi hg h⟩

/-- Exact whole-line mass of the kernel at any translate. -/
theorem kernel_mass (hu : 0 < u) (t : ℝ) :
    Integrable (fun x => kernel u (x + t)) ∧ (∫ x : ℝ, kernel u (x + t)) = 2 / u := by
  have hl : Set.EqOn (fun x => exp (u * x)) (kernel u) (Set.Iic 0) := by
    intro x hx
    rw [kernel, abs_of_nonpos (Set.mem_Iic.mp hx), neg_mul_neg]
  have hr : Set.EqOn (fun x => exp (-u * x)) (kernel u) (Set.Ioi 0) := by
    intro x hx
    rw [kernel, abs_of_pos (Set.mem_Ioi.mp hx)]
  have hi : Integrable (kernel u) := by
    rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
    exact ⟨(integrableOn_exp_mul_Iic hu 0).congr_fun hl measurableSet_Iic,
      (integrableOn_exp_mul_Ioi (neg_neg_of_pos hu) 0).congr_fun hr measurableSet_Ioi⟩
  refine ⟨hi.comp_add_right t, ?_⟩
  rw [integral_add_right_eq_self (kernel u),
    ← integral_add_compl (measurableSet_Iic (a := (0 : ℝ))) hi, Set.compl_Iic,
    ← setIntegral_congr_fun measurableSet_Iic hl,
    ← setIntegral_congr_fun measurableSet_Ioi hr,
    integral_exp_mul_Iic hu, integral_exp_mul_Ioi (neg_neg_of_pos hu),
    mul_zero, mul_zero, exp_zero]
  ring

theorem peak_mass (hu : 0 < u) (S : Finset ℝ) (L : ℝ) :
    Integrable (fun x => peak u S (x - L)) ∧
      (∫ x, peak u S (x - L)) ≤ (S.card : ℝ) * (2 / u) := by
  let g := fun a x => kernel u (x - L + a)
  have hk (a : ℝ) : Integrable (g a) ∧ (∫ x, g a x) = 2 / u := by
    have he : g a = fun x => kernel u (x + (a - L)) := by
      funext x
      dsimp [g]
      rw [show x - L + a = x + (a - L) by ring]
    rw [he]
    exact kernel_mass hu _
  obtain ⟨hi, hle⟩ := compare_integral
    (f := fun x => peak u S (x - L))
    ((peak_continuous u S).comp (continuous_id.sub continuous_const)).measurable
    (fun _ => peak_nonneg _ _ _) (integrable_finset_sum S (f := g) (fun a _ => (hk a).1))
    (fun x => peak_le_sum u (x - L) S)
  refine ⟨hi, hle.trans_eq ?_⟩
  rw [integral_finset_sum S (f := g) (fun a _ => (hk a).1)]
  simp only [(hk _).2, sum_const, nsmul_eq_mul]

theorem response_mass (hu : 0 < u) (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    {m : ℕ} (hD : ∀ i, (D i).card ≤ m) (i : ι) (L : ℝ) :
    Integrable (fun x => response u w D i (x - L)) ∧
      (∫ x, response u w D i (x - L)) ≤ 2 / u * (m : ℝ) ^ 2 := by
  let g := fun j x => w j * peak u (differences (D i) (D j)) (x - L)
  have hg (j : ι) (_ : j ∈ Finset.univ) : Integrable (g j) :=
    (peak_mass hu _ _).1.const_mul _
  refine ⟨integrable_finset_sum Finset.univ hg, ?_⟩
  unfold response
  rw [integral_finset_sum Finset.univ hg]
  calc
    _ ≤ ∑ j, w j * (2 / u * (m : ℝ) ^ 2) := by
      refine sum_le_sum fun j _ => ?_
      dsimp [g]
      rw [integral_const_mul]
      apply mul_le_mul_of_nonneg_left _ (hw j)
      refine (peak_mass hu _ _).2.trans ?_
      rw [mul_comm (2 / u)]
      exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast difference_count (hD i) (hD j)) (by positivity)
    _ = _ := by rw [← Finset.sum_mul, hw1, one_mul]

/-- For ell = -log w this is exp(-w exp(-v)). -/
def damping (ell v : ℝ) : ℝ := exp (-exp (-ell - v))

lemma damping_le (ell v : ℝ) : damping ell v ≤ 1 :=
  exp_le_one_iff.mpr (neg_nonpos.mpr (exp_pos _).le)

lemma damping_measurable (ell : ℝ) : Measurable (damping ell) := by
  have hc : Continuous (damping ell) := by unfold damping; fun_prop
  exact hc.measurable

def base (ell L v : ℝ) : ℝ := damping ell v * gate L v

lemma base_nonneg (ell L v : ℝ) : 0 ≤ base ell L v :=
  mul_nonneg (exp_pos _).le (gate_nonneg _ _)

lemma base_le_one (ell L v : ℝ) : base ell L v ≤ 1 :=
  (mul_le_of_le_one_right (exp_pos _).le (gate_le L v)).trans (damping_le ell v)

lemma base_measurable (ell L : ℝ) : Measurable (base ell L) :=
  (damping_measurable ell).mul (gate_measurable L)

/-- A direct majorant on the negative half-line avoids substitution in the
improper integral. The part up to -ell costs at most one. -/
theorem base_mass {ell : ℝ} (he : 0 ≤ ell) (hL : 0 ≤ L) :
    Integrable (base ell L) ∧ (∫ x, base ell L x) ≤ ell + L + 1 := by
  let f := (Set.Iic (-ell)).indicator (fun x => exp ell * exp x)
  let g := (Set.Icc (-ell) L).indicator (fun _ => (1 : ℝ))
  have hf : Integrable f := by
    exact (integrable_indicator_iff measurableSet_Iic).mpr
      ((integrableOn_exp_Iic (-ell)).const_mul _)
  have hg : Integrable g :=
    (integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_const (measure_Icc_lt_top.ne))
  have hdom (x : ℝ) : base ell L x ≤ (f + g) x := by
    rw [Pi.add_apply]
    by_cases hx : x ≤ -ell
    · have hg0 : 0 ≤ g x := by dsimp [g, Set.indicator]; split <;> norm_num
      apply le_add_of_le_of_nonneg _ hg0
      dsimp [f]
      rw [indicator_of_mem (show x ∈ Set.Iic (-ell) from hx), ← Real.exp_add]
      refine (mul_le_of_le_one_right (exp_pos _).le (gate_le _ _)).trans ?_
      exact exp_le_exp.mpr (by linarith [Real.add_one_le_exp (-ell - x)])
    · dsimp [f]
      rw [indicator_of_notMem (show x ∉ Set.Iic (-ell) from hx), zero_add]
      by_cases hx' : x ≤ L
      · dsimp [g]
        rw [indicator_of_mem (show x ∈ Set.Icc (-ell) L from ⟨(not_le.mp hx).le, hx'⟩)]
        exact base_le_one _ _ _
      · simp [g, base, gate, hx']
  obtain ⟨hi, hle⟩ := compare_integral (base_measurable ell L) (base_nonneg ell L) (hf.add hg) hdom
  refine ⟨hi, hle.trans_eq ?_⟩
  simp only [Pi.add_apply, integral_add hf hg]
  dsimp [f, g]
  rw [integral_indicator measurableSet_Iic, integral_const_mul, integral_exp_Iic,
      ← Real.exp_add, add_neg_cancel, Real.exp_zero, integral_indicator measurableSet_Icc,
      setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Icc, max_eq_left (by linarith)]
  ring

end Integrals

/-- The same restricted integral is bounded both by the base mass and
by the number of available differences. These bounds are per label. -/
def surcharge (u L ell : ℝ) (w : ι → ℝ) (D : ι → Finset ℝ) (i : ι) (v : ℝ) : ℝ :=
  base ell L v * response u w D i (v - L)

theorem surcharge_bounds (hu : 0 < u) (hL : 0 ≤ L) {ell : ℝ} (he : 0 ≤ ell)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) {m : ℕ} (hD : ∀ i, (D i).card ≤ m)
    (i : ι) :
    Integrable (surcharge u L ell w D i) ∧
      (∫ x, surcharge u L ell w D i x) ≤ min (ell + L + 1) (2 / u * (m : ℝ) ^ 2) := by
  have hm : Measurable (surcharge u L ell w D i) :=
    (base_measurable ell L).mul ((response_continuous u w D i).measurable.comp
      (measurable_id.sub measurable_const))
  have h0 (x : ℝ) : 0 ≤ surcharge u L ell w D i x :=
    mul_nonneg (base_nonneg _ _ _) (response_nonneg u hw _ _ _)
  obtain ⟨hb, hbi⟩ := base_mass he hL
  obtain ⟨hi, hle⟩ := compare_integral hm h0 hb (fun x =>
    mul_le_of_le_one_right (base_nonneg _ _ _) (response_le_one hu.le hw hw1 _ _ _))
  obtain ⟨hr, hri⟩ := response_mass hu hw hw1 hD i L
  exact ⟨hi, le_min (hle.trans hbi) ((integral_mono hi hr (fun x =>
    mul_le_of_le_one_left (response_nonneg u hw _ _ _) (base_le_one _ _ _))).trans hri)⟩

/-- A tangent at the larger point gives the needed bound, also for nonintegral p. -/
lemma power_increment {x y R : ℝ} (hp : 1 ≤ p) (hy : 0 ≤ y) (hxy : y ≤ x)
    (hxR : x ≤ R) :
    x ^ p ≤ y ^ p + p * R ^ (p - 1) * (x - y) := by
  obtain h | h := hxy.eq_or_lt
  · rw [h, sub_self, mul_zero, add_zero]
  have hx := hy.trans_lt h
  have hr : -1 ≤ y / x - 1 := by linarith [div_nonneg hy hx.le]
  have ht := mul_le_mul_of_nonneg_left (one_add_mul_self_le_rpow_one_add hr hp)
      (Real.rpow_nonneg hx.le p)
  rw [show (1 : ℝ) + (y / x - 1) = y / x by ring,
    ← Real.mul_rpow hx.le (div_nonneg hy hx.le), mul_div_cancel₀ y hx.ne'] at ht
  have he : x ^ p * (1 + p * (y / x - 1)) = x ^ p - p * x ^ (p - 1) * (x - y) := by
    rw [Real.rpow_sub_one hx.ne']
    field_simp
    ring
  rw [he] at ht
  have hscale := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx.le hxR (sub_nonneg.mpr hp))
      (zero_le_one.trans hp)) (sub_nonneg.mpr hxy)
  linarith

def slope (p α ρ : ℝ) : ℝ := p * (1 + α + ρ) ^ (p - 1)

lemma slope_nonneg (hp : 1 ≤ p) (hα : 0 ≤ α) (hρ : 0 ≤ ρ) : 0 ≤ slope p α ρ :=
  mul_nonneg (zero_le_one.trans hp) (Real.rpow_nonneg (by linarith) _)

def integrand (p u L α ρ ell : ℝ) (w : ι → ℝ) (D : ι → Finset ℝ) (i : ι) (v : ℝ) : ℝ :=
  damping ell v * profile u L α ρ w D i v ^ p

lemma integrand_le (hp : 1 ≤ p) (hu : 0 ≤ u) (hL : 0 ≤ L)
    (hα : 0 ≤ α) (hρ : 0 ≤ ρ) (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (ell : ℝ) (D : ι → Finset ℝ) (i : ι) (v : ℝ) :
    integrand p u L α ρ ell w D i v ≤
      base ell L v + slope p α ρ * (α * kernel u (v - L) +
      ρ * exp (-L) * surcharge u L ell w D i v) := by
  have h1 := mul_nonneg hα (kernel_pos u (v - L)).le
  have h2 := mul_nonneg (mul_nonneg hρ (exp_pos (-L)).le)
    (mul_nonneg (gate_nonneg L v) (response_nonneg u hw D i (v - L)))
  have hg : gate L v ≤ profile u L α ρ w D i v := by
    unfold profile
    exact (le_add_of_nonneg_right h1).trans (le_add_of_nonneg_right h2)
  have hgpow : gate L v ^ p = gate L v := by
    unfold gate
    split
    · exact Real.one_rpow _
    · exact Real.zero_rpow (by linarith : p ≠ 0)
  have ht := power_increment hp (gate_nonneg L v) hg (profile_le hu hL hα hρ hw hw1 _ _ _)
  rw [hgpow] at ht
  apply (mul_le_mul_of_nonneg_left ht (show 0 ≤ damping ell v from (exp_pos _).le)).trans
  have hex := mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left h1 (damping_le ell v)) (slope_nonneg hp hα hρ)
  unfold profile surcharge base slope
  unfold slope at hex
  linarith only [hex]

theorem label_cost (hp : 1 ≤ p) (hu : 0 < u) (hL : 0 ≤ L)
    (hα : 0 ≤ α) (hρ : 0 ≤ ρ) {ell : ℝ} (he : 0 ≤ ell)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) {m : ℕ} (hD : ∀ i, (D i).card ≤ m)
    (i : ι) :
    Integrable (integrand p u L α ρ ell w D i) ∧
    (∫ x, integrand p u L α ρ ell w D i x) ≤
      ell + L + 1 + slope p α ρ * (α * (2 / u) +
        ρ * exp (-L) * min (ell + L + 1) (2 / u * (m : ℝ) ^ 2)) := by
  have hm : Measurable (integrand p u L α ρ ell w D i) :=
    (damping_measurable _).mul ((Real.continuous_rpow_const (zero_le_one.trans hp)).measurable.comp
      (profile_measurable u L α ρ w D i))
  have h0 (x : ℝ) : 0 ≤ integrand p u L α ρ ell w D i x :=
    mul_nonneg (exp_pos _).le (Real.rpow_nonneg (profile_nonneg hα hρ hw _ _ _ _ _) _)
  obtain ⟨hb, hbi⟩ := base_mass he hL
  obtain ⟨hs, hsi⟩ := surcharge_bounds hu hL he hw hw1 hD i
  obtain ⟨hk, hki⟩ := kernel_mass hu (-L)
  simp only [← sub_eq_add_neg] at hk hki
  have hcc := hs.const_mul (ρ * exp (-L))
  have hkc := hk.const_mul α
  have hsum := (hkc.add hcc).const_mul (slope p α ρ)
  obtain ⟨hi, hle⟩ := compare_integral hm h0 (hb.add hsum)
    (integrand_le hp hu.le hL hα hρ hw hw1 _ _ _)
  refine ⟨hi, hle.trans ?_⟩
  simp only [Pi.add_apply] at hsum ⊢
  rw [integral_add hb hsum, integral_const_mul, integral_add hkc hcc,
      integral_const_mul, integral_const_mul, hki]
  exact add_le_add hbi (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsi (mul_nonneg hρ (exp_pos _).le)))
    (slope_nonneg hp hα hρ))

section Total

def entropy (w : ι → ℝ) : ℝ := ∑ i, w i * (-log (w i))

def truncated (w : ι → ℝ) (m : ℕ) : ℝ := ∑ i, w i * min (-log (w i)) ((m : ℝ) ^ 2)

def cutoff (w : ι → ℝ) (m : ℕ) : ℝ := log (2 * (1 + truncated w m))

def constant (p u α ρ : ℝ) : ℝ :=
  1 + log 2 + slope p α ρ * (2 * α / u + ρ * (1 + 1 / u))

/-- This is the full weighted cost, with the actual damping exp(-w_i exp(-v)). -/
def totalCost (p u L α ρ : ℝ) (w : ι → ℝ) (D : ι → Finset ℝ) : ℝ :=
  ∑ i, w i * ∫ v : ℝ, exp (-(w i * exp (-v))) * profile u L α ρ w D i v ^ p

lemma surprisal_nonneg (hw : ∀ i, 0 < w i) (hw1 : ∑ i, w i = 1) (i : ι) :
    0 ≤ -log (w i) := by
  have hi : w i ≤ 1 :=
    (Finset.single_le_sum (f := w) (fun j _ => (hw j).le) (Finset.mem_univ i)).trans_eq hw1
  exact neg_nonneg.mpr (Real.log_nonpos (hw i).le hi)

lemma truncated_nonneg (hw : ∀ i, 0 < w i) (hw1 : ∑ i, w i = 1) (m : ℕ) :
    0 ≤ truncated w m :=
  sum_nonneg fun i _ => mul_nonneg (hw i).le
    (le_min (surprisal_nonneg hw hw1 i) (sq_nonneg _))

lemma cutoff_bounds (hw : ∀ i, 0 < w i) (hw1 : ∑ i, w i = 1) (m : ℕ) :
    0 ≤ cutoff w m ∧ exp (-(cutoff w m)) ≤ 1 / 2 ∧
      exp (cutoff w m) = 2 * (1 + truncated w m) := by
  have ha := truncated_nonneg hw hw1 m
  have he : exp (cutoff w m) = 2 * (1 + truncated w m) := Real.exp_log (by linarith)
  refine ⟨Real.log_nonneg (by linarith), ?_, he⟩
  rw [Real.exp_neg, he, ← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

/-- Truncate the logarithms separately before taking the weighted mean. -/
lemma weighted_min (hu : 0 < u) (hu1 : u ≤ 1) (hL : 0 ≤ L)
    (hw : ∀ i, 0 < w i) (hw1 : ∑ i, w i = 1) (m : ℕ) :
    (∑ i, w i * min (-log (w i) + L + 1) (2 / u * (m : ℝ) ^ 2)) ≤
      L + 1 + 2 / u * truncated w m := by
  have hb (i : ι) : min (-log (w i) + L + 1) (2 / u * (m : ℝ) ^ 2) ≤
      L + 1 + 2 / u * min (-log (w i)) ((m : ℝ) ^ 2) := by
    rcases le_total (-log (w i)) ((m : ℝ) ^ 2) with h | h
    · rw [min_eq_left h]
      have hu2 : 1 ≤ 2 / u := by rw [le_div_iff₀ hu]; linarith
      apply (min_le_left _ _).trans
      linarith [mul_le_mul_of_nonneg_right hu2 (surprisal_nonneg hw hw1 i)]
    · rw [min_eq_right h]
      exact (min_le_right _ _).trans (le_add_of_nonneg_left (by linarith))
  calc
    _ ≤ ∑ i, (w i * (L + 1) + 2 / u * (w i * min (-log (w i)) ((m : ℝ) ^ 2))) := by
      refine sum_le_sum fun i _ => ?_
      apply (mul_le_mul_of_nonneg_left (hb i) (hw i).le).trans_eq
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, hw1, one_mul, ← Finset.mul_sum]
      rfl

lemma weighted_surcharge (hu : 0 < u) (hu1 : u ≤ 1)
    (hw : ∀ i, 0 < w i) (hw1 : ∑ i, w i = 1) (m : ℕ) :
    let L := cutoff w m
    exp (-L) * (∑ i, w i * min (-log (w i) + L + 1) (2 / u * (m : ℝ) ^ 2)) ≤
      1 + 1 / u := by
  obtain ⟨hL, _, he⟩ := cutoff_bounds hw hw1 m
  dsimp only
  apply (mul_le_mul_of_nonneg_left (weighted_min hu hu1 hL hw hw1 m) (exp_pos _).le).trans
  rw [mul_add]
  refine add_le_add ?_ ?_
  · apply (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (exp_pos _).le).trans_eq
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  · rw [Real.exp_neg, he]
    have ha := truncated_nonneg hw hw1 m
    have hd : 0 < 1 + truncated w m := by linarith
    field_simp
    linarith

/-- The cost estimate of Section 2 with the explicit additive constant. -/
theorem total_cost_le (hp : 1 ≤ p) (hu : 0 < u) (hu1 : u ≤ 1)
    (hα : 0 ≤ α) (hρ : 0 ≤ ρ)
    (hw : ∀ i, 0 < w i) (hw1 : ∑ i, w i = 1) {m : ℕ} (hD : ∀ i, (D i).card ≤ m) :
    totalCost p u (cutoff w m) α ρ w D ≤
      entropy w + log (1 + truncated w m) + constant p u α ρ := by
  let L := cutoff w m
  let C := slope p α ρ
  let r := fun i => min (-log (w i) + L + 1) (2 / u * (m : ℝ) ^ 2)
  have hL : 0 ≤ L := (cutoff_bounds hw hw1 m).1
  have hC : 0 ≤ C := slope_nonneg hp hα hρ
  have hc (i : ι) : (∫ v : ℝ, exp (-(w i * exp (-v))) *
      profile u L α ρ w D i v ^ p) ≤
      -log (w i) + L + 1 + C * (α * (2 / u) + ρ * exp (-L) * r i) := by
    have h := (label_cost hp hu hL hα hρ (surprisal_nonneg hw hw1 i)
      (fun j => (hw j).le) hw1 hD i).2
    simpa only [integrand, damping, neg_neg, Real.exp_sub, Real.exp_log (hw i),
      Real.exp_neg, div_eq_mul_inv] using h
  have hsum : totalCost p u L α ρ w D ≤
      entropy w + (L + 1 + C * (α * (2 / u))) +
      C * ρ * (exp (-L) * ∑ i, w i * r i) := by
    calc
      _ ≤ ∑ i, (w i * (-log (w i)) + w i * (L + 1 + C * (α * (2 / u))) +
          C * ρ * exp (-L) * (w i * r i)) := by
        refine sum_le_sum fun i _ => ?_
        apply (mul_le_mul_of_nonneg_left (hc i) (hw i).le).trans_eq
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, hw1,
          one_mul, ← Finset.mul_sum, mul_assoc (C * ρ)]
        rfl
  have hs : exp (-L) * (∑ i, w i * r i) ≤ 1 + 1 / u := weighted_surcharge hu hu1 hw hw1 m
  have hlog : L = log 2 + log (1 + truncated w m) :=
    Real.log_mul (by norm_num) (by linarith [truncated_nonneg hw hw1 m])
  apply hsum.trans
  apply (add_le_add le_rfl (mul_le_mul_of_nonneg_left hs (mul_nonneg hC hρ))).trans_eq
  rw [hlog]
  unfold constant
  dsimp [C]
  ring

end Total

section Gamma

open ProbabilityTheory

/-- The pushforward of the Gamma(u,1) law under the natural logarithm. -/
def shiftLaw (u : ℝ) : Measure ℝ := (gammaMeasure u 1).map Real.log

lemma shift_probability (hu : 0 < u) : IsProbabilityMeasure (shiftLaw u) := by
  letI := isProbabilityMeasure_gammaMeasure hu zero_lt_one
  exact Measure.isProbabilityMeasure_map Real.measurable_log.aemeasurable

/-- The indicator in the last term of the profile keeps a strictly positive
kernel moment of the actual shift law. -/
theorem shift_moments (hu : 0 < u) :
    0 < (∫ x, kernel u x ∂shiftLaw u) ∧
    0 < (∫ x in Set.Ici 0, kernel u x ∂shiftLaw u) := by
  letI := shift_probability hu
  have hi : Integrable (kernel u) (shiftLaw u) := by
    refine (integrable_const (1 : ℝ)).mono' (kernel_continuous u).aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_pos (kernel_pos _ _)]
      exact kernel_le_one hu.le x
  have hset : 0 < shiftLaw u (Set.Ici 0) := by
    rw [shiftLaw, Measure.map_apply Real.measurable_log measurableSet_Ici]
    apply lt_of_lt_of_le (b := gammaMeasure u 1 (Set.Ioi 1))
    · rw [gammaMeasure, withDensity_apply _ measurableSet_Ioi]
      apply (lintegral_pos_iff_support (measurable_gammaPDFReal u 1).ennreal_ofReal).mpr
      apply lt_of_lt_of_le (b := (volume.restrict (Set.Ioi (1 : ℝ))) (Set.Ioi 1))
      · rw [Measure.restrict_apply measurableSet_Ioi, Set.inter_self]
        exact isOpen_Ioi.measure_pos volume ⟨2, by norm_num⟩
      · apply measure_mono
        intro x hx
        exact (ENNReal.ofReal_pos.mpr
          (gammaPDFReal_pos hu zero_lt_one (zero_lt_one.trans (Set.mem_Ioi.mp hx)))).ne'
    · exact measure_mono fun x hx => Real.log_nonneg (Set.mem_Ioi.mp hx).le
  have hs : Set.Ici (0 : ℝ) ⊆ Function.support (kernel u) :=
    fun _ _ => (kernel_pos _ _).ne'
  constructor
  · exact (integral_pos_iff_support_of_nonneg (fun _ => (kernel_pos _ _).le) hi).mpr
      (hset.trans_le (measure_mono hs))
  · apply (setIntegral_pos_iff_support_of_nonneg_ae
      (Filter.Eventually.of_forall fun _ => (kernel_pos _ _).le) hi.integrableOn).mpr
    exact hset.trans_le (measure_mono (Set.subset_inter hs (Set.Subset.refl _)))

/-- The log-Gamma tail used to pay for the first cutoff. -/
theorem shift_tail (hu : 0 < u) (y : ℝ) :
    (shiftLaw u).real (Set.Iio y) ≤ exp (u * y) / Real.Gamma (1 + u) := by
  letI := isProbabilityMeasure_gammaMeasure hu zero_lt_one
  have hsub : Real.log ⁻¹' Set.Iio y ⊆ Set.Iic (exp y) := by
    intro x hx
    rcases le_or_gt x 0 with h | h
    · exact h.trans (exp_pos _).le
    · exact ((Real.log_lt_iff_lt_exp h).mp hx).le
  have hle : (shiftLaw u).real (Set.Iio y) ≤ (gammaMeasure u 1).real (Set.Iic (exp y)) := by
    rw [shiftLaw, measureReal_def, Measure.map_apply Real.measurable_log measurableSet_Iio]
    exact measureReal_mono hsub
  apply hle.trans
  rw [← cdf_eq_real, cdf_gammaMeasure_eq_integral hu zero_lt_one]
  let f := fun x : ℝ => (1 / Real.Gamma u) * x ^ (u - 1)
  have hG := Real.Gamma_pos_of_pos hu
  have he : (∫ x in Set.Icc 0 (exp y), f x) = exp (u * y) / Real.Gamma (1 + u) := by
    dsimp [f]
    rw [integral_const_mul, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (exp_pos y).le,
      integral_rpow (Or.inl (by linarith : -1 < u - 1)), sub_add_cancel,
      Real.zero_rpow hu.ne', sub_zero, Real.rpow_def_of_pos (exp_pos _) _, Real.log_exp,
      add_comm (1 : ℝ) u, Real.Gamma_add_one hu.ne', mul_comm y u]
    field_simp
  have hf : IntegrableOn f (Set.Icc 0 (exp y)) := by
    by_contra h
    have hp : 0 < exp (u * y) / Real.Gamma (1 + u) :=
      div_pos (exp_pos _) (Real.Gamma_pos_of_pos (by linarith))
    exact hp.ne' (he.symm.trans (integral_undef h))
  apply le_trans (b := ∫ x in Set.Iic (exp y), (Set.Icc 0 (exp y)).indicator f x)
  · refine integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun _ => gammaPDFReal_nonneg hu zero_lt_one _)
      (hf.integrable_indicator measurableSet_Icc).integrableOn ?_
    filter_upwards [ae_restrict_mem (measurableSet_Iic (a := exp y))] with x hx
    by_cases h : 0 ≤ x
    · rw [indicator_of_mem (show x ∈ Set.Icc 0 (exp y) from ⟨h, hx⟩), gammaPDFReal,
          if_pos h, Real.one_rpow, one_mul]
      exact mul_le_of_le_one_right (mul_nonneg (by positivity) (Real.rpow_nonneg h _))
        (exp_le_one_iff.mpr (neg_nonpos.mpr h))
    · rw [indicator_of_notMem (show x ∉ Set.Icc 0 (exp y) from fun h' => h h'.1),
          gammaPDFReal, if_neg h]
  · rw [setIntegral_indicator measurableSet_Icc, Set.inter_eq_self_of_subset_right
      (show Set.Icc 0 (exp y) ⊆ Set.Iic (exp y) from fun _ h => h.2), he]

end Gamma

/-- Coefficient of the translated kernel in equation (6). -/
def edgeFactor (u : ℝ) : ℝ :=
  1 / ((∫ x, kernel u x ∂shiftLaw u) * Real.Gamma (1 + u))

/-- Coefficient of the gated difference correction in equation (6). -/
def recoveryFactor (u : ℝ) : ℝ :=
  2 / (∫ x in Set.Ici 0, kernel u x ∂shiftLaw u)

def forecast (u : ℝ) (w : ι → ℝ) (D : ι → Finset ℝ) (m : ℕ) : ι → ℝ → ℝ :=
  profile u (cutoff w m) (edgeFactor u) (recoveryFactor u) w D

/-- All rows use the same family of bounded nonnegative Borel functions.
The active set and the value selected in each column may vary from row to row. -/
def Covers (u : ℝ) (w : ι → ℝ) (D : ι → Finset ℝ) (f : ι → ℝ → ℝ) : Prop :=
  (∀ i, Measurable (f i)) ∧ (∃ R : ℝ, ∀ i v, 0 ≤ f i v ∧ f i v ≤ R) ∧
    ∀ (S : Finset ι) (a : ι → ℝ), (∀ i ∈ S, a i ∈ D i) →
      0 < ∑ i ∈ S, w i * exp (a i) →
      let z := log (∑ i ∈ S, w i * exp (a i))
      1 ≤ ∑ i ∈ S, w i * exp (a i - z) * (∫ x, f i (z - a i - x) ∂shiftLaw u)

def price (p : ℝ) (w : ι → ℝ) (f : ι → ℝ → ℝ) : ℝ :=
  ∑ i, w i * ∫ v : ℝ, exp (-(w i * exp (-v))) * f i v ^ p

/-- A real integral alone would also return zero for a divergent price. -/
def FinitePrice (p : ℝ) (w : ι → ℝ) (f : ι → ℝ → ℝ) : Prop :=
  ∀ i, Integrable (fun v : ℝ => exp (-(w i * exp (-v))) * f i v ^ p)

/-- Starting from the finite height sets and the mixture weights, obtain
the simultaneous coverage and the full integral price with the stated constant. -/
theorem upper_certificate (hp : 1 ≤ p) (hu : 0 < u) (hu1 : u ≤ 1)
    (hw : ∀ i, 0 < w i) (hw1 : ∑ i, w i = 1) {m : ℕ} (hD : ∀ i, (D i).card ≤ m) :
    Covers u w D (forecast u w D m) ∧
      FinitePrice p w (forecast u w D m) ∧
      price p w (forecast u w D m) ≤
        entropy w + log (1 + truncated w m) + constant p u (edgeFactor u) (recoveryFactor u) := by
  letI := shift_probability hu
  obtain ⟨hM, hP⟩ := shift_moments hu
  have hG := Real.Gamma_pos_of_pos (show 0 < 1 + u by linarith)
  have he : 0 ≤ edgeFactor u := (div_pos zero_lt_one (mul_pos hM hG)).le
  have hr : 0 ≤ recoveryFactor u := (div_pos (by norm_num) hP).le
  obtain ⟨hL, hcut, _⟩ := cutoff_bounds hw hw1 m
  have hw0 : ∀ i, 0 ≤ w i := fun i => (hw i).le
  have hfinite : FinitePrice p w (forecast u w D m) := by
    intro i
    have h := (label_cost hp hu hL he hr (surprisal_nonneg hw hw1 i) hw0 hw1 hD i).1
    unfold integrand at h
    simpa only [forecast, damping, neg_neg, Real.exp_sub, Real.exp_log (hw i),
      Real.exp_neg, div_eq_mul_inv] using h
  refine ⟨?_, hfinite, total_cost_le hp hu hu1 he hr hw hw1 hD⟩
  refine ⟨fun i => profile_measurable _ _ _ _ _ _ _, ⟨1 + edgeFactor u + recoveryFactor u,
    fun i v => ⟨profile_nonneg he hr hw0 _ _ _ _ _, profile_le hu.le hL he hr hw0 hw1 _ _ _⟩⟩, ?_⟩
  intro S a ha hs
  apply row_compensation (μ := shiftLaw u) hu.le hu1 hL hcut he hr hw0 hw1 _ _ ha hs
  · intro y _
    apply (shift_tail hu y).trans_eq
    unfold edgeFactor
    field_simp
  · unfold recoveryFactor
    rw [div_mul_cancel₀ _ hP.ne']

/-- Section 2 after the exponential race. Here d is the assignment root
D^u. The race itself is an input, and no coverage or cost estimate is assumed. -/
theorem upper_from_race (hu : 0 < u) (hu1 : u < 1)
    (hw : ∀ i, 0 < w i) (hw1 : ∑ i, w i = 1) {m : ℕ} (hD : ∀ i, (D i).card ≤ m)
    {J d : ℝ} (hJ : 0 ≤ J) (hd : 0 < d)
    (race : ∀ f : ι → ℝ → ℝ, Covers u w D f →
      FinitePrice (1 / (1 - u)) w f →
      Real.Gamma u * J ≤ d * (price (1 / (1 - u)) w f) ^ (1 - u)) :
    let p := 1 / (1 - u)
    Real.Gamma u ^ p * (J / d) ^ p ≤
      entropy w + log (1 + truncated w m) + constant p u (edgeFactor u) (recoveryFactor u) := by
  let p := 1 / (1 - u)
  have hb : 0 < 1 - u := sub_pos.mpr hu1
  have hp : 1 ≤ p := (le_div_iff₀ hb).mpr (by linarith)
  obtain ⟨hc, hfinite, hcost⟩ := upper_certificate hp hu hu1.le hw hw1 hD
  let f := forecast u w D m
  have hprice : 0 ≤ price p w f := by
    obtain ⟨_, ⟨_, hr⟩, _⟩ := hc
    exact sum_nonneg fun i _ => mul_nonneg (hw i).le (integral_nonneg fun v =>
      mul_nonneg (exp_pos _).le (Real.rpow_nonneg (hr i v).1 p))
  have hratio : Real.Gamma u * (J / d) ≤ (price p w f) ^ (1 - u) := by
    rw [← mul_div_assoc, div_le_iff₀ hd, mul_comm _ d]
    exact race _ hc hfinite
  have hg := Real.Gamma_pos_of_pos hu
  have hbound := Real.rpow_le_rpow (mul_nonneg hg.le (div_nonneg hJ hd.le)) hratio
    (zero_le_one.trans hp)
  rw [Real.mul_rpow hg.le (div_nonneg hJ hd.le), ← Real.rpow_mul hprice,
      show (1 - u) * p = 1 from mul_div_cancel₀ _ hb.ne', Real.rpow_one] at hbound
  exact hbound.trans hcost

end TruncatedEntropy
