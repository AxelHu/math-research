import SliceOscillations.Averages.Envelope

/-! Finite and infinite weak (1,1) inequalities, with constant one.
The index n is the number of terms, starting at time zero. -/

noncomputable section
set_option maxHeartbeats 360000
namespace SliceOscillations.Averages.Maximal

open MeasureTheory Measure Function Real Set Filter Topology Metric
open scoped NNReal ENNReal

open Forward Envelope

def avg (u : ℕ → ℝ) (n : ℕ) := (n:ℝ)⁻¹ * ∑ i ∈ Finset.range n, u i

variable {X : Type*} {r : ℕ → X → ℝ} {t : ℝ}

def exceeds (r : ℕ → X → ℝ) (t : ℝ) :=
  {x | ∃ n, t < avg (fun i => r i x) n}

theorem cover (ht : 0 < t) : exceeds r t ⊆ ⋃ n, event r t n := by
  rintro x ⟨n,h⟩
  cases n with
  | zero => simp [avg,not_lt.mpr ht.le] at h
  | succ n =>
    have hn : 0 < ((n+1:ℕ):ℝ) := by positivity
    rw [avg,inv_mul_eq_div,lt_div_iff₀ hn] at h
    refine mem_iUnion.mpr ⟨n+1,lt_of_lt_of_le ?_ (contains (r := r) (t := t) le_rfl x)⟩
    rw [partialSum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    linarith

variable [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
variable {P : (X → ℝ) → X → ℝ}

theorem finite (p : Stationary μ P) (o : Orbit μ P r) (ht : 0 < t) (N : ℕ) :
    μ.real (event r t N) ≤ (∫ x, r 0 x ∂μ) / t := by
  have i := Envelope.integrable o t N
  have j := (integrable_const (μ := μ) t).indicator (measurable_event o t N)
  have a := integral_mono_ae i (((o.integrable 0).sub j).add (p.maps i))
    (Envelope.pointwise p o t N)
  simp only [Pi.add_apply,Pi.sub_apply] at a
  rw [integral_add (f := fun x => r 0 x - (event r t N).indicator (fun _ => t) x) ((o.integrable 0).sub j) (p.maps i),
    integral_sub (o.integrable 0) j,integral_indicator (measurable_event o t N),
    setIntegral_const,smul_eq_mul,p.mass i] at a
  exact (le_div_iff₀ ht).mpr (by linarith)

theorem weak (p : Stationary μ P) (o : Orbit μ P r) (ht : 0 < t) :
    μ (exceeds r t) ≤ ENNReal.ofReal ((∫ x, r 0 x ∂μ) / t) := by
  refine (measure_mono (cover ht)).trans ?_
  rw [(Envelope.monotone r t).measure_iUnion]
  refine iSup_le fun n => ?_
  rw [← ofReal_measureReal (measure_ne_top μ (event r t n))]
  exact ENNReal.ofReal_le_ofReal (finite p o ht n)

end SliceOscillations.Averages.Maximal
