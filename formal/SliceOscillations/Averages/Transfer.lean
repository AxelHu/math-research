import SliceOscillations.Averages.Maximal

/-! From convergent models to Cesàro convergence of absolute errors.
The approximation error is controlled by an orbit of a stationary operator. -/

noncomputable section
set_option maxHeartbeats 360000
namespace SliceOscillations.Averages.Transfer

open MeasureTheory Measure Function Real Set Filter Topology Metric
open scoped NNReal ENNReal

open Forward Maximal

variable {X : Type*} {r D : ℕ → X → ℝ} {t : ℝ}

def bad (D : ℕ → X → ℝ) (t : ℝ) :=
  {x | ∃ᶠ n in atTop, t < avg (fun i => |D i x|) n}

theorem comparison {u v a : ℕ → ℝ} (h : ∀ i, u i ≤ v i + a i) (n : ℕ) :
    avg u n ≤ avg v n + avg a n := by
  rw [avg,avg,avg,← mul_add,← Finset.sum_add_distrib]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => h i) (by positivity)

theorem inclusion {x : X} (ht : 0 < t) {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 0))
    (h : ∀ n, |D n x| ≤ u n + r n x) (hx : x ∈ bad D t) : x ∈ exceeds r (t/2) := by
  have e : ∀ᶠ n in atTop, avg u n < t/2 :=
    hu.cesaro.eventually (gt_mem_nhds (by positivity))
  change ∃ᶠ n in atTop, t < avg (fun i => |D i x|) n at hx
  obtain ⟨n,a,b⟩ := (hx.and_eventually e).exists
  exact ⟨n,by linarith [comparison h n]⟩

variable [MeasurableSpace X] {μ : Measure X} {P : (X → ℝ) → X → ℝ}

def Approximate (μ : Measure X) (P : (X → ℝ) → X → ℝ) (D : ℕ → X → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ r, Orbit μ P r ∧ (∫ x, r 0 x ∂μ) < ε ∧
    ∀ᵐ x ∂μ, ∃ u : ℕ → ℝ, Tendsto u atTop (𝓝 0) ∧ ∀ n, |D n x| ≤ u n + r n x

variable [IsFiniteMeasure μ]

theorem null (p : Stationary μ P) (a : Approximate μ P D) (ht : 0 < t) : μ (bad D t) = 0 := by
  by_contra ne
  have pos := ENNReal.toReal_pos ne (measure_ne_top μ (bad D t))
  obtain ⟨r,o,e,h⟩ := a ((μ (bad D t)).toReal * (t/2)) (by positivity)
  have sub : bad D t ≤ᵐ[μ] exceeds r (t/2) := by
    filter_upwards [h] with x hx
    obtain ⟨u,hu,b⟩ := hx
    exact inclusion ht hu b
  have c := (measure_mono_ae sub).trans (Maximal.weak p o (half_pos ht))
  have nn := integral_nonneg_of_ae o.nonneg
  have q := ENNReal.toReal_mono ENNReal.ofReal_ne_top c
  rw [ENNReal.toReal_ofReal (div_nonneg nn (half_pos ht).le),le_div_iff₀ (half_pos ht)] at q
  exact e.not_ge q

theorem cesaro (p : Stationary μ P) (a : Approximate μ P D) :
    ∀ᵐ x ∂μ, Tendsto (avg (fun i => |D i x|)) atTop (𝓝 0) := by
  have many : ∀ᵐ x ∂μ, ∀ k : ℕ, x ∉ bad D (1 / ((k:ℝ)+1)) := by
    refine ae_all_iff.mpr fun k => ae_iff.mpr ?_
    simpa only [not_not,setOf_mem_eq] using null p a (by positivity : 0 < 1 / ((k:ℝ)+1))
  filter_upwards [many] with x h
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt hε
  have e : ∀ᶠ n in atTop, avg (fun i => |D i x|) n ≤ 1/((k:ℝ)+1) := by
    simpa only [bad,mem_setOf_eq,not_frequently,not_lt] using h k
  filter_upwards [e] with n hn
  have pos : 0 ≤ avg (fun i => |D i x|) n :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg pos]
  exact hn.trans_lt hk

end SliceOscillations.Averages.Transfer
