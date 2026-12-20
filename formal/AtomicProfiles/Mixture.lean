import AtomicProfiles.Scales

/-! The countable circle mixture, with unused probability at zero. -/

noncomputable section
namespace AtomicProfiles
open MeasureTheory SpectralThresholds

def components (ν : ℕ → Measure Torus) (p : ℕ → ℝ) : ℕ → Measure Torus
  | 0 => ENNReal.ofReal (1 - ∑' i, p i) • Measure.dirac 0
  | i+1 => ENNReal.ofReal (p i) • ν i

def mixture (ν : ℕ → Measure Torus) (p : ℕ → ℝ) := Measure.sum (components ν p)

variable {b : ℕ} (ν : ℕ → Measure Torus) {p : ℕ → ℝ}

lemma mixture_probability [∀ i, IsProbabilityMeasure (ν i)]
    (hp : ∀ i, 0 ≤ p i) (hps : Summable p) (hw : ∑' i, p i ≤ 1) :
    IsProbabilityMeasure (mixture ν p) := by
  constructor
  rw [mixture, Measure.sum_apply _ MeasurableSet.univ, tsum_eq_zero_add' ENNReal.summable]
  simp only [components, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg hp hps,
    ← ENNReal.ofReal_add (sub_nonneg.mpr hw) (tsum_nonneg hp),
    sub_add_cancel, ENNReal.ofReal_one]

lemma mixture_invariant (hν : ∀ i, MeasurePreserving (times b) (ν i) (ν i)) :
    MeasurePreserving (times b) (mixture ν p) (mixture ν p) := by
  have ht := (hν 0).measurable
  refine ⟨ht, ?_⟩
  rw [mixture, Measure.map_sum ht.aemeasurable]
  congr 1
  funext i
  cases i with
  | zero => rw [components, Measure.map_smul, Measure.map_dirac, times, smul_zero]
  | succ i => rw [components, Measure.map_smul, (hν i).map_eq]

lemma mixture_misses {A : Set Torus} {c : ℝ} (hp : ∀ i, 0 ≤ p i)
    (hps : Summable p) (hm : ∀ i, ENNReal.ofReal c ≤ ν i Aᶜ) :
    ENNReal.ofReal (c * ∑' i, p i) ≤ mixture ν p Aᶜ := by
  rw [mixture, Measure.sum_apply_of_countable, tsum_eq_zero_add' ENNReal.summable,
    mul_comm c, ENNReal.ofReal_mul (tsum_nonneg hp),
    ENNReal.ofReal_tsum_of_nonneg hp hps, ← ENNReal.tsum_mul_right]
  apply le_add_left
  apply ENNReal.tsum_le_tsum
  intro i
  rw [components, Measure.smul_apply, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (hm i) (zero_le _)

end AtomicProfiles
