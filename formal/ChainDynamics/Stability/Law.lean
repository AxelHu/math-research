import ChainDynamics.Stability.Boolean

/-! A concrete perturbation of a uniform chain law. Each prefix receives
two units before normalization, and the distinguished set receives one. -/

noncomputable section

namespace AnalyticSpectrum.Uncross.Boolean

open MeasureTheory Finset
open scoped ENNReal

variable {d : ℕ}

def base (d : ℕ) : Measure (X d) :=
  ∑ j ∈ range (d + 1), Measure.dirac (initialPart d j)

theorem base_total (d : ℕ) : base d Set.univ = (d : ℝ≥0∞) + 1 := by
  rw [base, Measure.finset_sum_apply]
  simp

instance base_finite (d : ℕ) : IsFiniteMeasure (base d) :=
  ⟨by rw [base_total]; exact ENNReal.add_lt_top.mpr ⟨ENNReal.natCast_lt_top _, ENNReal.one_lt_top⟩⟩

def volume (d : ℕ) : ℝ := ((d : ℝ) + 1) + ((d : ℝ) + 1) + 1

def delta (d : ℕ) : ℝ := (volume d)⁻¹

theorem volume_pos (d : ℕ) : 0 < volume d := by unfold volume; positivity

theorem delta_pos (d : ℕ) : 0 < delta d := inv_pos.mpr (volume_pos d)

def law (A : X d) : ProbabilityMeasure (X d) :=
  ⟨ENNReal.ofReal (delta d) • ((base d + base d) + Measure.dirac A), by
    constructor
    rw [Measure.smul_apply, Measure.add_apply, Measure.add_apply, base_total, measure_univ,
      smul_eq_mul]
    have hv : ENNReal.ofReal (volume d) =
        ((d : ℝ≥0∞) + 1) + ((d : ℝ≥0∞) + 1) + 1 := by
      unfold volume
      rw [ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_natCast, ENNReal.ofReal_one]
    rw [← hv, ← ENNReal.ofReal_mul (delta_pos d).le, delta, inv_mul_cancel₀ (volume_pos d).ne',
      ENNReal.ofReal_one]⟩

theorem base_integral (f : X d → ℝ) :
    (∫ x, f x ∂base d) = ∑ j ∈ range (d + 1), f (initialPart d j) := by
  have hi (j : ℕ) : Integrable f (Measure.dirac (initialPart d j)) :=
    test f (Measure.dirac (initialPart d j))
  rw [base, integral_finset_sum_measure (fun j _ => hi j)]
  exact sum_congr rfl fun _ _ => integral_dirac _ _

theorem law_integral (A : X d) (f : X d → ℝ) :
    (∫ x, f x ∂(law A : Measure (X d))) =
      delta d * (2 * (∑ j ∈ range (d + 1), f (initialPart d j)) + f A) := by
  have hi : Integrable f (base d) := by
    have h : IntegrableOn f (↑(Finset.univ : Finset (X d))) (base d) := IntegrableOn.finset
    simpa only [coe_univ, integrableOn_univ] using h
  have hd' : Integrable f (Measure.dirac A) := test f _
  change (∫ x, f x ∂ENNReal.ofReal (delta d) • ((base d + base d) + Measure.dirac A)) = _
  rw [integral_smul_measure, ENNReal.toReal_ofReal (delta_pos d).le, smul_eq_mul,
    integral_add_measure (hi.add_measure hi) hd', integral_add_measure hi hi, integral_dirac,
    base_integral, two_mul]

theorem law_difference (A B : X d) (f : X d → ℝ) :
    (∫ x, f x ∂(law A : Measure (X d))) - (∫ x, f x ∂(law B : Measure (X d))) =
      delta d * (f A - f B) := by
  rw [law_integral, law_integral]
  ring

theorem law_tv (A B : X d) : tv (law A) (law B) ≤ delta d := by
  apply tv_le
  intro U hU
  rw [← bit_mass hU, ← bit_mass hU, law_difference, abs_mul, abs_of_pos (delta_pos d)]
  have h : |bit U A - bit U B| ≤ 1 := by
    by_cases ha : A ∈ U <;> by_cases hb : B ∈ U <;> simp [bit, ha, hb]
  exact (mul_le_mul_of_nonneg_left h (delta_pos d).le).trans_eq (mul_one _)

theorem decreasing_digits (A : X d) {i j : ℕ} (hij : i < j) (hj : j < d) :
    (∫ x, digit j x ∂(law A : Measure (X d))) < (∫ x, digit i x ∂(law A : Measure (X d))) := by
  have hdif : 1 ≤ ∑ k ∈ range (d + 1),
      (digit i (initialPart d k) - digit j (initialPart d k)) := by
    have hn (k : ℕ) (_ : k ∈ range (d + 1)) :
        0 ≤ digit i (initialPart d k) - digit j (initialPart d k) := by
      by_cases hy : j ∈ (initialPart d k).val
      · simp [digit, hy, isInitial_part d k i j hij.le hy]
      · by_cases hx : i ∈ (initialPart d k).val <;> simp [digit, hx, hy]
    have hmem : i + 1 ∈ range (d + 1) := mem_range.mpr (by omega)
    apply le_trans _ (single_le_sum hn hmem)
    have hi : i ∈ (initialPart d (i + 1)).val := mem_range.mpr (by omega)
    have hn' : j ∉ (initialPart d (i + 1)).val := fun h => by
      have hj' : j < min d (i + 1) := mem_range.mp h
      omega
    simp [digit, hi, hn']
  have hA : digit j A - digit i A ≤ 1 := by unfold digit; split_ifs <;> norm_num
  rw [sum_sub_distrib] at hdif
  rw [law_integral, law_integral]
  exact mul_lt_mul_of_pos_left (by linarith only [hdif, hA]) (delta_pos d)

def chain (d : ℕ) := (range (d + 1)).image (initialPart d)

theorem ordered_chain (d : ℕ) : Ordered (chain d : Set (X d)) := by
  intro x hx y hy
  obtain ⟨i, _, rfl⟩ := mem_image.mp hx
  obtain ⟨j, _, rfl⟩ := mem_image.mp hy
  exact (le_total i j).imp (fun h => initialPart_mono d h) (fun h => initialPart_mono d h)

theorem law_outside (A : X d) :
    (law A : Measure (X d)).real (chain d : Set (X d))ᶜ ≤ delta d := by
  let U := (chain d : Set (X d))ᶜ
  have hz : ∑ j ∈ range (d + 1), bit U (initialPart d j) = 0 := by
    apply sum_eq_zero
    intro j hj
    exact Set.indicator_of_notMem (show initialPart d j ∉ U from fun he =>
      he (mem_image_of_mem _ hj)) _
  rw [← bit_mass (chain d).finite_toSet.measurableSet.compl, law_integral, hz, mul_zero, zero_add]
  have h : bit U A ≤ 1 := by by_cases he : A ∈ U <;> simp [bit, he]
  exact (mul_le_mul_of_nonneg_left h (delta_pos d).le).trans_eq (mul_one _)

end AnalyticSpectrum.Uncross.Boolean
