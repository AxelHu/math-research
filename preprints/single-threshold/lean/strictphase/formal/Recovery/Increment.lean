import Recovery.Truncate
import Recovery.Powers

/-! # Power increment estimates from sparsity and a second moment -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace Recovery
open FlagRecovery.Barrier Heights Slices
open scoped BoundedContinuousFunction

section Powers

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {ν μ : Measure X} {K : Set X} {G : ℕ → X → ℝ≥0∞}
    {f : X →ᵇ ℝ} {x : X} {n m : ℕ}
variable [BorelSpace X] (g : Layers ν μ K G)
variable [IsFiniteMeasureOnCompacts ν] [SigmaFinite ν] {C D : ℝ}
variable (a : Fits ν μ K G C) (s : Second ν G D)
variable {τ : ℝ} (ht : 0 < τ) (hu : τ < 1)

def power (G : ℕ → X → ℝ≥0∞) (τ : ℝ) (n : ℕ) (x : X) :=
  level G n x ^ (1-τ)

def result (G : ℕ → X → ℝ≥0∞) (τ : ℝ) (x : X) :=
  profile G x ^ (1-τ)

omit [MetricSpace X] [MeasurableSpace X] in
lemma power_nn (G : ℕ → X → ℝ≥0∞) (τ : ℝ) (n : ℕ) (x : X) : 0 ≤ power G τ n x :=
  Real.rpow_nonneg (level_nn _ _ _) _

include g hu

omit [BorelSpace X] [IsFiniteMeasureOnCompacts ν] in
lemma power_limit : ∀ᵐ x ∂ν, Tendsto (fun n ↦ power G τ n x) atTop (𝓝 (result G τ x)) := by
  filter_upwards [level_limit g] with x hx
  exact ((Real.continuous_rpow_const (sub_pos.mpr hu).le).tendsto _).comp hx

include ht

omit [BorelSpace X] [IsFiniteMeasureOnCompacts ν] [SigmaFinite ν] in
lemma local_upper (n : ℕ) : ∀ᵐ x ∂ν, power G τ n x ≤ level G n x + K.indicator (fun _ ↦ τ) x := by
  filter_upwards [retained g n] with x hx
  by_cases hk : x ∈ K
  · have hh := tangent ht hu (level_nn G n x) one_pos
    rw [one_rpow,one_rpow,mul_one,mul_one] at hh
    rw [indicator_of_mem hk,power]
    linarith only [hh,mul_nonneg ht.le (level_nn G n x)]
  have he := not_not.mp (mt hx hk)
  rw [power,he,Real.zero_rpow (sub_pos.mpr hu).ne',indicator_of_notMem hk,zero_add]

omit [SigmaFinite ν] in
lemma power_int (n : ℕ) : Integrable (power G τ n) ν := by
  have hm : Measurable (power G τ n) :=
    (Real.continuous_rpow_const (sub_pos.mpr hu).le).measurable.comp (level_meas g n)
  have hk := g.trace.compact
  refine ((level_int g n).add
    (patch_integrable ν hk.measurableSet hk.measure_lt_top.ne τ)).mono' hm.aestronglyMeasurable ?_
  filter_upwards [local_upper g ht hu n] with x hx
  rw [Real.norm_eq_abs,abs_of_nonneg (power_nn _ _ _ _)]
  exact hx

omit [SigmaFinite ν] in
include a in
theorem initial (hf : Test K f) :
    |value ν f (power G τ 1)| ≤ 1 + C + ν.real K := by
  have hk := g.trace.compact
  have hh := (a.2 1 one_pos f hf)
  rw [Nat.cast_one,one_mul] at hh
  have hp := patch_integrable ν hk.measurableSet hk.measure_lt_top.ne τ
  have hi := weighted (level_int g 1) f
  have hu' := integral_mono_ae (weighted (power_int g ht hu 1) f) (hi.add hp) (by
    filter_upwards [local_upper g ht hu 1] with x hx
    refine (mul_le_mul_of_nonneg_left hx (hf.nonneg x)).trans ?_
    rw [mul_add,Pi.add_apply]
    exact add_le_add le_rfl (hf.product_le _ (indicator_nonneg (fun _ _ ↦ ht.le) _)))
  simp only [Pi.add_apply] at hu'
  rw [integral_add hi hp,patch_total ν hk.measurableSet] at hu'
  have hl := mul_le_of_le_one_left (show 0 ≤ ν.real K from measureReal_nonneg) hu.le
  rw [abs_of_nonneg (show 0 ≤ value ν f (power G τ 1) from integral_nonneg
    fun x ↦ mul_nonneg (hf.nonneg x) (power_nn _ _ _ _))]
  unfold value at *
  linarith only [hu',hl,(abs_le.mp hh).2,(mean_bounds g hf).2]

end Powers

section Upper

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {ν μ : Measure X} {K : Set X} {G : ℕ → X → ℝ≥0∞}
    {f : X →ᵇ ℝ} {x : X} {n m : ℕ}
variable [BorelSpace X] (g : Layers ν μ K G)
variable [IsFiniteMeasureOnCompacts ν] [SigmaFinite ν] {C D : ℝ}
variable (a : Fits ν μ K G C) (s : Second ν G D)
variable {τ : ℝ} (ht : 0 < τ) (hu : τ < 1)

def step (F : ℕ → X → ℝ) (n : ℕ) (x : X) := F (n+2) x - F (n+1) x

def change (ν : Measure X) (f : X →ᵇ ℝ) (F : ℕ → X → ℝ) (n : ℕ) :=
  value ν f (F (n+2)) - value ν f (F (n+1))

omit [IsFiniteMeasureOnCompacts ν] [SigmaFinite ν] in
lemma step_int {F : ℕ → X → ℝ} (h : ∀ n, Integrable (F n) ν) (f : X →ᵇ ℝ) (n : ℕ) :
    Integrable (fun x ↦ f x * step F n x) ν :=
  weighted ((h (n+2)).sub (h (n+1))) _

omit [IsFiniteMeasureOnCompacts ν] [SigmaFinite ν] in
lemma transfer {F : ℕ → X → ℝ} (h : ∀ n, Integrable (F n) ν) (f : X →ᵇ ℝ) (n : ℕ) :
    (∫ x, f x * step F n x ∂ν) = change ν f F n := by
  simp only [step,mul_sub,integral_sub (weighted (h (n+2)) f) (weighted (h (n+1)) f)]
  rfl

include g ht hu

lemma change_upper (hf : Test K f) (n : ℕ) :
    change ν f (power G τ) n ≤ z τ n * change ν f (level G) n + τ * ν.real K * z τ n := by
  obtain ⟨E,he,hv,hvol,ha⟩ := tiny g (n+1)
  let b := τ * (exp (n:ℝ))^(1-τ)
  have hb : 0 ≤ b := mul_nonneg ht.le (Real.rpow_pos_of_pos (exp_pos _) _).le
  have hp := patch_integrable ν he hv b
  have hi := (step_int (level_int g) f n).const_mul (z τ n)
  have hj := step_int (power_int g ht hu) f n
  have hh : ∀ᵐ x ∂ν, f x * step (power G τ) n x ≤
      z τ n * (f x * step (level G) n x) + E.indicator (fun _ ↦ b) x := by
    filter_upwards [ha,level_mono g (Nat.le_succ (n+1)),level_le g (n+2)] with x hx ho ht'
    by_cases h : x ∈ E
    · rw [indicator_of_mem h]
      have hd := upper_difference ht hu (level_nn _ _ _) ho (exp_pos (n:ℝ))
      rw [z_base] at hd
      refine (mul_le_mul_of_nonneg_left hd (hf.nonneg x)).trans ?_
      rw [mul_add,mul_left_comm (f x)]
      exact add_le_add le_rfl (hf.product_le x hb)
    have heq := le_antisymm (ht'.trans_eq (hx h)) ho
    simp only [step,power,heq,sub_self,mul_zero,indicator_of_notMem h,add_zero,le_rfl]
  have htot := integral_mono_ae hj (hi.add hp) hh
  simp only [Pi.add_apply] at htot
  rw [integral_add hi hp,integral_const_mul,transfer (level_int g),transfer (power_int g ht hu),
    patch_total ν he] at htot
  refine htot.trans (add_le_add le_rfl ((mul_le_mul_of_nonneg_left hvol hb).trans ?_))
  have heq : b * (exp (-(↑(n+1):ℝ))*ν.real K) =
      τ * ν.real K * exp ((n:ℝ)*(1-τ) - ((n:ℝ)+1)) := by
    unfold b
    rw [Real.rpow_def_of_pos (exp_pos _),log_exp,Nat.cast_succ,sub_eq_add_neg _ ((n:ℝ)+1),
      exp_add]
    ring
  rw [heq]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith))
    (mul_nonneg ht.le measureReal_nonneg)

end Upper

section Lower

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {ν μ : Measure X} {K : Set X} {G : ℕ → X → ℝ≥0∞}
    {f : X →ᵇ ℝ} {x : X} {n m : ℕ}
variable [BorelSpace X] (g : Layers ν μ K G)
variable [IsFiniteMeasureOnCompacts ν] [SigmaFinite ν] {C D : ℝ}
variable (a : Fits ν μ K G C) (s : Second ν G D)
variable {τ : ℝ} (ht : 0 < τ) (hu : τ < 1)

include ht hu

omit [MeasurableSpace X] [BorelSpace X] in
lemma weighted_low (hf : Test K f) {n : ℕ} (hx : level G (n+1) x ≤ level G (n+2) x) :
    factor τ * z τ n * (f x * step (level G) n x) -
      (factor τ * z τ n / threshold τ n) * level G (n+2) x ^ 2 ≤
    f x * step (power G τ) n x := by
  have hn := lower_difference ht hu (level_nn _ _ _) hx (threshold_pos ht n)
  rw [scaled ht] at hn
  have hh := mul_le_mul_of_nonneg_left hn (hf.nonneg x)
  have hs : 0 ≤ (factor τ * z τ n / threshold τ n) * level G (n+2) x ^ 2 :=
    mul_nonneg (div_nonneg (mul_nonneg (factor_pos hu).le (z_pos _ _).le)
      (threshold_pos ht n).le) (sq_nonneg _)
  unfold step power
  simp only [div_eq_mul_inv] at hh ⊢
  have he := hf.product_le x hs
  simp only [div_eq_mul_inv] at he
  linarith only [he,hh]

omit [SigmaFinite ν] in
include g s in
theorem change_lower (hf : Test K f) (n : ℕ) :
    factor τ * z τ n * change ν f (level G) n - big D * τ * z (τ/2) n ≤
    change ν f (power G τ) n := by
  let c := factor τ * z τ n / threshold τ n
  have hc : 0 ≤ c :=
    div_nonneg (mul_nonneg (factor_pos hu).le (z_pos _ _).le) (threshold_pos ht n).le
  have hi := (step_int (level_int g) f n).const_mul (factor τ * z τ n)
  have hj := (s.2 (n+2)).1.const_mul c
  have hh := integral_mono_ae (hi.sub hj) (step_int (power_int g ht hu) f n)
    ((level_mono g (Nat.le_succ (n+1))).mono fun x hx ↦ weighted_low ht hu hf hx)
  simp only [Pi.sub_apply] at hh
  rw [integral_sub hi hj,integral_const_mul,integral_const_mul,transfer (level_int g),
    transfer (power_int g ht hu)] at hh
  exact (sub_le_sub_left ((mul_le_mul_of_nonneg_left (s.2 (n+2)).2 hc).trans
    (penalty_bound ht hu s.1 n)) _).trans hh

end Lower

section Variation

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {ν μ : Measure X} {K : Set X} {G : ℕ → X → ℝ≥0∞}
    {f : X →ᵇ ℝ} {x : X} {n m : ℕ}
variable [BorelSpace X] (g : Layers ν μ K G)
variable [IsFiniteMeasureOnCompacts ν] [SigmaFinite ν] {C D : ℝ}
variable (a : Fits ν μ K G C) (s : Second ν G D)
variable {τ : ℝ} (ht : 0 < τ) (hu : τ < 1)

def allowance (τ C D V : ℝ) :=
  τ * V + slack τ * (1 + 2*C) + big D * τ

omit [IsFiniteMeasureOnCompacts ν] [SigmaFinite ν] in
include a g in
lemma change_bound (hf : Test K f) (n : ℕ) :
    change ν f (level G) n ≤ 1 + 2*C := by
  have h₁ := (abs_le.mp (a.2 (n+1) (by omega) f hf)).1
  have h₂ := (abs_le.mp (a.2 (n+2) (by omega) f hf)).2
  have h₃ := (mean_bounds g hf).2
  push_cast at h₁ h₂
  unfold change
  linarith only [h₁,h₂,h₃]

include ht hu

lemma allowance_nn {V C D : ℝ} (hc : 0 ≤ C) (hd : 0 ≤ D) (hv : 0 ≤ V) :
    0 ≤ allowance τ C D V :=
  add_nonneg (add_nonneg (mul_nonneg ht.le hv)
    (mul_nonneg (slack_nn ht hu) (by positivity))) (mul_nonneg (big_nn hd) ht.le)

include a s g in
theorem approx (hf : Test K f) (n : ℕ) :
    |change ν f (power G τ) n - z τ n * change ν f (level G) n| ≤
      allowance τ C D (ν.real K) * z (τ/2) n := by
  have hc := a.1
  have hh := mul_nonneg (big_nn s.1) ht.le
  have hv := mul_nonneg ht.le (show 0 ≤ ν.real K from measureReal_nonneg)
  have ht₁ := change_upper g ht hu hf n
  have ht₂ := change_lower g s ht hu hf n
  have hu₁ : 0 ≤ slack τ * (1+2*C) := mul_nonneg (slack_nn ht hu) (by positivity)
  have hd := mul_le_mul (change_bound g a hf n) (gap ht hu)
    (sub_nonneg.mpr (factor_bound ht hu)) (by positivity)
  have hd' := mul_le_mul_of_nonneg_right hd (z_pos τ n).le
  have hsl := slow ht n
  rw [abs_le,allowance]
  constructor
  · linarith only [ht₂,hd',mul_le_mul_of_nonneg_left hsl hu₁,
      mul_nonneg hv (z_pos (τ/2) n).le]
  · linarith only [ht₁,mul_le_mul_of_nonneg_left hsl hv,
      mul_nonneg hu₁ (z_pos (τ/2) n).le,mul_nonneg hh (z_pos (τ/2) n).le]

end Variation

end Recovery
end
