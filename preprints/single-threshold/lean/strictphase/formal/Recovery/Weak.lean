import Recovery.Tests
import Recovery.Fractional
import Recovery.Logarithmic

/-! # Two weak limits of finite measures -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace Recovery
open FlagRecovery.Barrier Heights Slices
open scoped BoundedContinuousFunction

section Bundle

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {K : Set X}
    {ν μ : Measure X} {f : X →ᵇ ℝ}

omit [MetricSpace X] in
lemma finite_law {h : X → ℝ} (hi : Integrable h ν) (hn : ∀ x, 0 ≤ h x) :
    IsFiniteMeasure (ν.withDensity fun x ↦ ENNReal.ofReal (h x)) := by
  constructor
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hn)]
  exact ENNReal.ofReal_lt_top

/-- The value zero outside the integrable nonnegative domain only makes
the two parametrized families total functions. -/
def law (ν : Measure X) (h : X → ℝ) : FiniteMeasure X :=
  if a : Integrable h ν ∧ ∀ x, 0 ≤ h x then
    ⟨ν.withDensity (fun x ↦ ENNReal.ofReal (h x)),finite_law a.1 a.2⟩
  else 0

omit [MetricSpace X] in
lemma law_eq {h : X → ℝ} (hi : Integrable h ν) (hn : ∀ x, 0 ≤ h x) :
    (law ν h : Measure X) = ν.withDensity (fun x ↦ ENNReal.ofReal (h x)) := by
  rw [law,dif_pos (And.intro hi hn)]
  rfl

lemma law_mean {h : X → ℝ} (hi : Integrable h ν) (hn : ∀ x, 0 ≤ h x)
    (hm : Measurable h) (f : X →ᵇ ℝ) :
    mean (law ν h) f = value ν f h := by
  unfold mean value
  rw [law_eq hi hn,integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hn _),smul_eq_mul,mul_comm _ (f _)]

end Bundle

section Families

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {ν μ : Measure X} {K : Set X} {G : ℕ → X → ℝ≥0∞}
    {f : X →ᵇ ℝ} {x : X} {n m : ℕ}
variable [BorelSpace X] (g : Layers ν μ K G)
variable [IsFiniteMeasureOnCompacts ν] [SigmaFinite ν] {C D : ℝ}

def logarithmic (ν : Measure X) (F : X → ℝ) (R : ℝ) :=
  law ν (fun x ↦ min (F x) R / log R)

def fractional (ν : Measure X) (F : X → ℝ) (q : ℝ) :=
  law ν (fun x ↦ (1-q) * F x ^ q)

include g

omit [SigmaFinite ν] in
lemma logarithmic_mean {R : ℝ} (hr : 1 < R) (f : X →ᵇ ℝ) :
    mean (logarithmic ν (profile G) R) f =
      value ν f (fun x ↦ min (profile G x) R) / log R := by
  have hp : 0 < R := zero_lt_one.trans hr
  have hi := capped_int g (log R)
  unfold capped at hi
  rw [exp_log hp] at hi
  rw [logarithmic,law_mean (hi.div_const (log R))
    (fun x ↦ div_nonneg (le_min (profile_nn _ _) hp.le) (log_pos hr).le)
    (((profile_meas g).min measurable_const).div_const _)]
  unfold value
  simp only [← mul_div_assoc,integral_div]

lemma fractional_mean {q : ℝ} (hq : 0 < q) (h1 : q < 1) (f : X →ᵇ ℝ) :
    mean (fractional ν (profile G) q) f = (1-q) * value ν f (fun x ↦ profile G x ^ q) := by
  have hm := (Real.continuous_rpow_const hq.le).measurable.comp (profile_meas g)
  rw [fractional,law_mean ((powers g hq h1).const_mul (1-q))
    (fun x ↦ mul_nonneg (sub_nonneg.mpr h1.le) (Real.rpow_nonneg (profile_nn _ _) _))
    (measurable_const.mul hm)]
  unfold value
  simp only [mul_left_comm (f _) (1-q),integral_const_mul]

end Families

section Return

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {ν μ : Measure X} {K : Set X} {G : ℕ → X → ℝ≥0∞}
    {f : X →ᵇ ℝ} {x : X} {n m : ℕ}
variable [BorelSpace X] (g : Layers ν μ K G)
variable [IsFiniteMeasureOnCompacts ν] [SigmaFinite ν] {C D : ℝ}

structure Returns (ν μ : Measure X) (F : X → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ F x
  unbounded_mass : (∫⁻ x, ENNReal.ofReal (F x) ∂ν) = ∞
  integrable : ∀ q : ℝ, 0 < q → q < 1 → Integrable (fun x ↦ F x ^ q) ν
  limits : ∃ m : FiniteMeasure X, (m : Measure X) = μ ∧
    Tendsto (logarithmic ν F) atTop (𝓝 m) ∧ Tendsto (fractional ν F) (𝓝[<] 1) (𝓝 m)

include g in
theorem recovery : Returns ν μ (profile G) := by
  haveI := g.trace.prob
  haveI := nonempty_of_isProbabilityMeasure μ
  let m : FiniteMeasure X := ⟨μ,inferInstance⟩
  have hp : (m.mass : ℝ) ≠ 0 := by
    rw [← ENNReal.coe_toReal, m.ennreal_mass,show (m : Measure X) = μ from rfl,measure_univ,
      ENNReal.toReal_one]
    exact one_ne_zero
  refine ⟨profile_nn _,?_,fun _ hq hu ↦ powers g hq hu,m,rfl,?_,?_⟩
  · refine Eq.trans (lintegral_congr_ae ?_) (infinite g)
    filter_upwards [finite_density g] with x hx
    exact ENNReal.ofReal_toReal hx
  · refine weak (K := K) ?_ hp
    intro f hf
    refine (cap_real g hf).congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with R hr
    exact (logarithmic_mean g hr f).symm
  refine weak (K := K) ?_ hp
  intro f hf
  refine (power_real g hf).congr' ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (lt_mem_nhds (show (0:ℝ) < 1 by exact zero_lt_one))] with q h1 hq
  exact (fractional_mean g hq h1 f).symm

end Return

end Recovery
end
