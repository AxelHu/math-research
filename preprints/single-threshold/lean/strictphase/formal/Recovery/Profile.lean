import Slices.Application

/-! # The mass and energy of each retained layer -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace Recovery
open FlagRecovery.Barrier Heights Slices
open scoped BoundedContinuousFunction

section Levels

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {ν μ : Measure X} {K : Set X} {G : ℕ → X → ℝ≥0∞}
    {f : X →ᵇ ℝ} {x : X} {n m : ℕ}

def level (G : ℕ → X → ℝ≥0∞) (n : ℕ) (x : X) := (G n x).toReal

def profile (G : ℕ → X → ℝ≥0∞) (x : X) := (totalDensity G x).toReal

structure Test (K : Set X) (f : X →ᵇ ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ f x
  bound : ‖f‖ ≤ 1
  osc : Osc K 1 f

omit [MeasurableSpace X] in
lemma Test.le_one (hf : Test K f) (x : X) : f x ≤ 1 :=
  (le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le ((f.norm_coe_le_norm x).trans hf.bound))

omit [MeasurableSpace X] [MetricSpace X] in
lemma level_nn (G : ℕ → X → ℝ≥0∞) (n : ℕ) (x : X) : 0 ≤ level G n x := ENNReal.toReal_nonneg

omit [MeasurableSpace X] [MetricSpace X] in
lemma profile_nn (G : ℕ → X → ℝ≥0∞) (x : X) : 0 ≤ profile G x := ENNReal.toReal_nonneg

variable (g : Layers ν μ K G)
include g

lemma level_meas (n : ℕ) : Measurable (level G n) := (g.meas n).ennreal_toReal

lemma profile_meas : Measurable (profile G) := (total_meas g).ennreal_toReal

lemma level_int (n : ℕ) : Integrable (level G n) ν :=
  integrable_toReal_of_lintegral_ne_top (g.meas n).aemeasurable (finite_level g n)

lemma level_mono (h : n ≤ m) : ∀ᵐ x ∂ν, level G n x ≤ level G m x := by
  filter_upwards [ae_lt_top (g.meas m) (finite_level g m)] with x hx
  exact ENNReal.toReal_mono hx.ne (g.mono h x)

lemma retained (n : ℕ) : ∀ᵐ x ∂ν, level G n x ≠ 0 → x ∈ K := by
  have ht := (ae_withDensity_iff (g.meas n)).mp (g.trace.stays n)
  filter_upwards [ht] with x hx hn
  exact hx fun h ↦ hn (by simp [level,h])

lemma support : ∀ᵐ x ∂ν, profile G x ≠ 0 → x ∈ K := by
  filter_upwards [Slices.supported g] with x hx hn
  exact hx fun h ↦ hn (by simp [profile,h])

variable [SigmaFinite ν]

lemma level_le (n : ℕ) : ∀ᵐ x ∂ν, level G n x ≤ profile G x := by
  filter_upwards [finite_density g] with x hx
  exact ENNReal.toReal_mono hx (Slices.level_le x n)

lemma level_limit : ∀ᵐ x ∂ν, Tendsto (fun n ↦ level G n x) atTop (𝓝 (profile G x)) := by
  filter_upwards [finite_density g] with x hx
  exact (ENNReal.tendsto_toReal hx).comp (tendsto_atTop_iSup (fun i j hij ↦ g.mono hij x))

theorem stabilizes (n : ℕ) :
    ∃ E, MeasurableSet E ∧ ν E ≤ ENNReal.ofReal (exp (-(n:ℝ))*ν.real K) ∧
      ∀ᵐ x ∂ν, x ∉ E → profile G x = level G n x := by
  obtain ⟨E,he,hv,hh⟩ := stable g n
  exact ⟨E,he,hv,hh.mono fun _ hx ho ↦ congrArg ENNReal.toReal (hx ho)⟩

end Levels

section Area

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {ν μ : Measure X} {K : Set X} {G : ℕ → X → ℝ≥0∞}
    {f : X →ᵇ ℝ} {x : X} {n m : ℕ}
variable [BorelSpace X] (g : Layers ν μ K G)

def value (ν : Measure X) (f : X →ᵇ ℝ) (h : X → ℝ) := ∫ x, f x * h x ∂ν

def mean (μ : Measure X) (f : X →ᵇ ℝ) := ∫ x, f x ∂μ

def Fits (ν μ : Measure X) (K : Set X) (G : ℕ → X → ℝ≥0∞) (C : ℝ) :=
  0 ≤ C ∧ ∀ n : ℕ, 0 < n → ∀ f : X →ᵇ ℝ, Test K f →
    |value ν f (level G n) - (n:ℝ) * mean μ f| ≤ C

lemma weighted {h : X → ℝ} (hi : Integrable h ν) (f : X →ᵇ ℝ) :
    Integrable (fun x ↦ f x * h x) ν :=
  hi.bdd_mul f.continuous.aestronglyMeasurable (ae_of_all _ f.norm_coe_le_norm)

omit [BorelSpace X] [MeasurableSpace X] in
lemma Test.product_le (hf : Test K f) (x : X) {u : ℝ} (hu : 0 ≤ u) :
    f x * u ≤ u := mul_le_of_le_one_left hu (hf.le_one x)

lemma Test.mean_mem (hf : Test K f) (μ : Measure X) [IsProbabilityMeasure μ] :
    mean μ f ∈ Icc (0:ℝ) 1 := by
  refine ⟨integral_nonneg hf.nonneg,?_⟩
  have hh := integral_mono (f.integrable μ) (integrable_const (1:ℝ)) hf.le_one
  simpa only [integral_const,probReal_univ,smul_eq_mul,mul_one] using hh

omit [BorelSpace X] in
include g in
theorem fits : ∃ C, Fits ν μ K G C := by
  obtain ⟨C,hC,h⟩ := g.trace.test
  refine ⟨C,hC,fun n hn f hf ↦ ?_⟩
  have hh := h n hn f hf.bound hf.osc
  rw [integral_withDensity_eq_integral_toReal_smul (g.meas n)
    (ae_lt_top (g.meas n) (finite_level g n))] at hh
  simp only [smul_eq_mul,mul_comm _ (f _)] at hh
  exact hh

include g in
lemma mean_bounds (hf : Test K f) : mean μ f ∈ Icc (0:ℝ) 1 := by
  haveI := g.trace.prob
  exact hf.mean_mem _

end Area

section Moment

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {ν μ : Measure X} {K : Set X} {G : ℕ → X → ℝ≥0∞}
    {f : X →ᵇ ℝ} {x : X} {n m : ℕ}

def Second (ν : Measure X) (G : ℕ → X → ℝ≥0∞) (D : ℝ) :=
  0 ≤ D ∧ ∀ n : ℕ, Integrable (fun x ↦ (level G n x)^2) ν ∧
    (∫ x, (level G n x)^2 ∂ν) ≤ D * (((n:ℝ)+1)^2 * exp n)

theorem second (g : Layers ν μ K G) : ∃ D, Second ν G D := by
  obtain ⟨d,hd,h⟩ := g.squares
  refine ⟨d.toReal,ENNReal.toReal_nonneg,fun n ↦ ?_⟩
  have ht : d * toll n ≠ ∞ := ENNReal.mul_ne_top hd ENNReal.ofReal_ne_top
  have hu := ne_top_of_le_ne_top ht (h n)
  have hm : Measurable (fun x ↦ G n x ^ 2) := (g.meas n).pow_const _
  have hi := integrable_toReal_of_lintegral_ne_top hm.aemeasurable hu
  have he := integral_toReal hm.aemeasurable (ae_lt_top hm hu)
  have hh := he.trans_le (ENNReal.toReal_mono ht (h n))
  simp only [ENNReal.toReal_pow,ENNReal.toReal_mul,toll,
    ENNReal.toReal_ofReal (show 0 ≤ ((n:ℝ)+1)^2 * exp n by positivity)] at hi hh
  exact ⟨hi,hh⟩

end Moment

end Recovery
end
