import Recovery.Profile

/-! # Two cut heights for a spatial truncation -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace Recovery
open FlagRecovery.Barrier Heights Slices
open scoped BoundedContinuousFunction

section Cut

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {ν μ : Measure X} {K : Set X} {G : ℕ → X → ℝ≥0∞}
    {f : X →ᵇ ℝ} {x : X} {n m : ℕ}
variable [BorelSpace X] (g : Layers ν μ K G)
variable [IsFiniteMeasureOnCompacts ν] [SigmaFinite ν] {C D : ℝ}

def capped (G : ℕ → X → ℝ≥0∞) (t : ℝ) (x : X) := min (profile G x) (exp t)

omit [MetricSpace X] [MeasurableSpace X] in
lemma capped_nn (G : ℕ → X → ℝ≥0∞) (t : ℝ) (x : X) : 0 ≤ capped G t x :=
  le_min (profile_nn _ _) (exp_pos _).le

omit [MetricSpace X] [IsFiniteMeasureOnCompacts ν] [BorelSpace X] [SigmaFinite ν] in
lemma patch_integrable (ν : Measure X) {E : Set X} (he : MeasurableSet E)
    (hv : ν E ≠ ∞) (a : ℝ) : Integrable (E.indicator fun _ ↦ a) ν :=
  (integrable_indicator_iff he).mpr (integrableOn_const (C := a) hv)

omit [MetricSpace X] [IsFiniteMeasureOnCompacts ν] [BorelSpace X] [SigmaFinite ν] in
lemma patch_total (ν : Measure X) {E : Set X} (he : MeasurableSet E) (a : ℝ) :
    (∫ x, E.indicator (fun _ ↦ a) x ∂ν) = a * ν.real E := by
  rw [integral_indicator he,setIntegral_const,smul_eq_mul,mul_comm]

include g

omit [SigmaFinite ν] in
lemma capped_int (t : ℝ) : Integrable (capped G t) ν := by
  have hk := g.trace.compact
  refine (patch_integrable ν hk.measurableSet hk.measure_lt_top.ne (exp t)).mono'
    ((profile_meas g).min measurable_const).aestronglyMeasurable ?_
  filter_upwards [support g] with x hx
  rw [Real.norm_eq_abs,abs_of_nonneg (capped_nn _ _ _)]
  by_cases h : x ∈ K
  · rw [indicator_of_mem h]
    exact min_le_right _ _
  rw [indicator_of_notMem h,capped,not_not.mp (mt hx h)]
  exact min_le_left _ _

omit [IsFiniteMeasureOnCompacts ν] [BorelSpace X] in
lemma tiny (n : ℕ) :
    ∃ E, MeasurableSet E ∧ ν E ≠ ∞ ∧ ν.real E ≤ exp (-(n:ℝ))*ν.real K ∧
      ∀ᵐ x ∂ν, x ∉ E → profile G x = level G n x := by
  obtain ⟨E,he,hv,hh⟩ := stabilizes g n
  have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top hv
  rw [ENNReal.toReal_ofReal (mul_nonneg (exp_pos _).le measureReal_nonneg)] at ht
  exact ⟨E,he,ne_top_of_le_ne_top ENNReal.ofReal_ne_top hv,ht,hh⟩

end Cut

section Sandwich

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {ν μ : Measure X} {K : Set X} {G : ℕ → X → ℝ≥0∞}
    {f : X →ᵇ ℝ} {x : X} {n m : ℕ}
variable [BorelSpace X] (g : Layers ν μ K G)
variable [IsFiniteMeasureOnCompacts ν] [SigmaFinite ν] {C D : ℝ}
variable (a : Fits ν μ K G C) (s : Second ν G D)

include g

lemma cap_high (hf : Test K f) (t : ℝ) (m : ℕ) :
    value ν f (capped G t) ≤ value ν f (level G m) + exp (t - m) * ν.real K := by
  obtain ⟨E,he,hv,hu,hh⟩ := tiny g m
  have hp := patch_integrable ν he hv (exp t)
  have hi := weighted (level_int g m) f
  have hj := weighted (capped_int g t) f
  have ha : ∀ᵐ x ∂ν, f x * capped G t x ≤ f x * level G m x + E.indicator (fun _ ↦ exp t) x := by
    filter_upwards [hh] with x hx
    by_cases h : x ∈ E
    · rw [indicator_of_mem h]
      exact (hf.product_le x (capped_nn _ _ _)).trans ((min_le_right _ _).trans
        (le_add_of_nonneg_left (mul_nonneg (hf.nonneg _) (level_nn _ _ _))))
    rw [indicator_of_notMem h,add_zero,capped,hx h]
    exact mul_le_mul_of_nonneg_left (min_le_left _ _) (hf.nonneg _)
  have hr := integral_mono_ae hj (hi.add hp) ha
  simp only [Pi.add_apply] at hr
  rw [integral_add hi hp,patch_total ν he] at hr
  rw [sub_eq_add_neg,exp_add,mul_assoc]
  exact hr.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hu (exp_pos _).le))

omit g [MeasurableSpace X] [BorelSpace X] in
lemma cap_point (hf : Test K f) (t : ℝ) (h : level G n x ≤ profile G x) :
    f x * level G n x ≤ f x * capped G t x + exp (-t) * level G n x ^ 2 := by
  have hp := level_nn G n x
  by_cases he : level G n x ≤ exp t
  · exact (mul_le_mul_of_nonneg_left (le_min h he) (hf.nonneg x)).trans
      (le_add_of_nonneg_right (mul_nonneg (exp_pos _).le (sq_nonneg _)))
  refine (hf.product_le x hp).trans (le_add_of_nonneg_of_le (mul_nonneg (hf.nonneg _)
    (capped_nn _ _ _)) ?_)
  rw [exp_neg,le_inv_mul_iff₀ (exp_pos t),pow_two]
  exact mul_le_mul_of_nonneg_right (le_of_not_ge he) hp

include s in
lemma cap_low (hf : Test K f) (t : ℝ) (n : ℕ) :
    value ν f (level G n) ≤ value ν f (capped G t) + D * (((n:ℝ)+1)^2 * exp (n-t)) := by
  have hp := (s.2 n).1.const_mul (exp (-t))
  have hj := weighted (capped_int g t) f
  have hr := integral_mono_ae (weighted (level_int g n) f) (hj.add hp)
    ((level_le g n).mono fun _ hx ↦ cap_point hf t hx)
  simp only [Pi.add_apply] at hr
  rw [integral_add hj hp,integral_const_mul] at hr
  refine hr.trans (add_le_add le_rfl ((mul_le_mul_of_nonneg_left (s.2 n).2
    (exp_pos _).le).trans_eq ?_))
  rw [sub_eq_add_neg,exp_add]
  ring

end Sandwich

section Height

def low (t : ℝ) := ⌊t - 2 * log (t+2)⌋₊ + 1

def high (t : ℝ) := ⌊t⌋₊ + 1

lemma high_bounds {t : ℝ} (ht : 0 ≤ t) :
    t ≤ (high t : ℝ) ∧ (high t : ℝ) ≤ t+1 := by
  rw [high,Nat.cast_succ]
  exact ⟨(Nat.lt_floor_add_one _).le,add_le_add (Nat.floor_le ht) le_rfl⟩

lemma low_near (t : ℝ) : t - (low t : ℝ) ≤ 2 * log (t+2) := by
  rw [low,Nat.cast_succ]
  linarith only [Nat.lt_floor_add_one (t - 2 * log (t+2))]

lemma low_penalty {t : ℝ} (ht : 0 ≤ t) :
    ((low t : ℝ)+1)^2 * exp ((low t:ℝ) - t) ≤ 4 * exp 1 := by
  rcases le_total 0 (t-2 * log (t+2)) with h|h
  · have hh : (low t : ℝ) ≤ t-2 * log (t+2)+1 := by
      rw [low,Nat.cast_succ]
      exact add_le_add (Nat.floor_le h) le_rfl
    have hl := log_nonneg (by linarith : 1 ≤ t+2)
    have hu : (low t : ℝ)+1 ≤ t+2 := by linarith
    calc
      _ ≤ (t+2)^2 * exp (1 - 2 * log (t+2)) := by
        exact mul_le_mul (pow_le_pow_left₀ (by positivity) hu 2)
          (exp_le_exp.mpr (by linarith only [hh])) (exp_pos _).le (sq_nonneg _)
      _ = exp 1 := by
        rw [exp_sub,show (2:ℝ) * log (t+2) = (2:ℕ) * log (t+2) by norm_num,
          exp_nat_mul,exp_log (by positivity)]
        exact mul_div_cancel₀ _ (by positivity)
      _ ≤ _ := by linarith only [exp_pos 1]
  have hh : low t = 1 := by rw [low,Nat.floor_of_nonpos h,zero_add]
  rw [hh]
  push_cast
  rw [show ((1:ℝ)+1)^2 = 4 by norm_num]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by norm_num)

end Height

end Recovery
end
