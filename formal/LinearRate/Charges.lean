import LinearRate.Intervals
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The two inputs must lie in a common rank interval of small mass.
A layer-cake integral gives the sharp cubic error in the supporting line. -/

noncomputable section

namespace LinearRate

open AnalyticSpectrum.Uncross MeasureTheory Finset

variable {X : Type*} [Lattice X] (D : Dimension X)

variable [MeasurableSpace X] (op : Operations X) (μ : ProbabilityMeasure X)

def charge (i : ℕ) (z : X × X) : ℝ :=
  bit (reaches D i) z * (μ : Measure X).real (interval D i (D.dim z.1 + D.dim z.2))

include op in
theorem reaches_measurable (hd : Measurable D.dim) (i : ℕ) :
    MeasurableSet (reaches D i) := by
  have h : Measurable (lower D) :=
    (hd.comp measurable_fst).min (hd.comp measurable_snd)
  exact (measurableSet_lt (hd.comp op.meet) measurable_const).inter
    (measurableSet_le measurable_const h)

theorem interval_measurable (hd : Measurable D.dim) (i s : ℕ) :
    MeasurableSet (interval D i s) :=
  (measurableSet_le measurable_const hd).inter
    (measurableSet_le (measurable_const.add hd) measurable_const)

include op in
theorem charge_measurable (hd : Measurable D.dim) (i : ℕ) :
    Measurable (charge D μ i) := by
  have h := (measurable_of_countable
    (fun s : ℕ => (μ : Measure X).real (interval D i s))).comp
      ((hd.comp measurable_fst).add (hd.comp measurable_snd))
  exact (measurable_const.indicator (reaches_measurable D op hd i)).mul h

theorem charge_nonneg (i : ℕ) (z : X × X) : 0 ≤ charge D μ i z := by
  unfold charge bit
  exact mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _) ENNReal.toReal_nonneg

theorem charge_le_one (i : ℕ) (z : X × X) : charge D μ i z ≤ 1 := by
  by_cases h : z ∈ reaches D i
  · rw [charge, bit, Set.indicator_of_mem h]
    rw [one_mul]
    simpa only [measureReal_def, measure_univ, ENNReal.toReal_one] using
      measureReal_mono (μ := (μ : Measure X))
        (Set.subset_univ (interval D i (D.dim z.1 + D.dim z.2)))
  · rw [charge, bit, Set.indicator_of_notMem h, zero_mul]
    exact zero_le_one

include op in
theorem charge_test (hd : Measurable D.dim) (i : ℕ) : Test (charge D μ i) := by
  intro ν _
  exact bounded_integrable (charge_measurable D op μ hd i)
    (charge_nonneg D μ i) (charge_le_one D μ i) ν

theorem charge_eq (hd : Measurable D.dim) (i : ℕ) (z : X × X) :
    (∫ x, level D i z x ∂(μ : Measure X)) = charge D μ i z := by
  unfold level charge
  rw [integral_const_mul, bit_mass (interval_measurable D hd _ _)]

variable [OrderTop X]

theorem small_charge (i : ℕ) (t : ℝ) :
    ((μ : Measure X).prod (μ : Measure X)).real
        {z | z ∈ reaches D i ∧ charge D μ i z ≤ t} ≤ t ^ 2 := by
  classical
  let H := (range (2 * D.dim ⊤ + 1)).filter
    (fun s => (μ : Measure X).real (interval D i s) ≤ t)
  have aux (z : X × X) (hz : z ∈ reaches D i ∧ charge D μ i z ≤ t) :
      D.dim z.1 + D.dim z.2 ∈ H := by
    have h1 := D.strict.monotone (show z.1 ≤ ⊤ from le_top)
    have h2 := D.strict.monotone (show z.2 ≤ ⊤ from le_top)
    refine mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩
    have h := hz.2
    rw [charge, bit, Set.indicator_of_mem hz.1] at h
    exact (one_mul _).symm.le.trans h
  by_cases h : H.Nonempty
  · let s := H.max' h
    let A := interval D i s
    have hm : (μ : Measure X).real A ≤ t := (mem_filter.mp (H.max'_mem h)).2
    have hs : {z | z ∈ reaches D i ∧ charge D μ i z ≤ t} ⊆ A ×ˢ A := by
      intro z hz
      have hu : D.dim z.1 + D.dim z.2 ≤ s := H.le_max' _ (aux z hz)
      have hv : i ≤ min (D.dim z.1) (D.dim z.2) := hz.1.2
      exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
    refine (measureReal_mono hs).trans ?_
    rw [measureReal_prod_prod, ← sq]
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg hm _
  · have he : {z | z ∈ reaches D i ∧ charge D μ i z ≤ t} = ∅ :=
      Set.eq_empty_of_forall_notMem (fun z hz => h ⟨_, aux z hz⟩)
    rw [he, measureReal_empty]
    exact sq_nonneg t

private theorem integral_square_rev {t : ℝ} (ht : 0 ≤ t) :
    (∫ r in Set.Ioc 0 t, (t - r)^2) = t^3 / 3 := by
  rw [← intervalIntegral.integral_of_le ht]
  rw [intervalIntegral.integral_comp_sub_left (fun r : ℝ => r ^ 2) t]
  rw [sub_self, sub_zero, integral_pow]
  norm_num

include op in
theorem charge_tangent (hd : Measurable D.dim) (i : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    let ρ := (μ : Measure X).prod (μ : Measure X)
    t * (∫ z, bit (reaches D i) z ∂ρ) - t^3 / 3 ≤
      ∫ z, charge D μ i z ∂ρ := by
  let ρ := (μ : Measure X).prod (μ : Measure X)
  let g := bit (reaches D i)
  let f := fun z => max 0 (t * g z - charge D μ i z)
  have hg : Measurable g := measurable_const.indicator (reaches_measurable D op hd i)
  have hi : Integrable g ρ := (integrable_const _).indicator (reaches_measurable D op hd i)
  have hm : Measurable f := measurable_const.max
    ((measurable_const.mul hg).sub (charge_measurable D op μ hd i))
  have hp (z) : 0 ≤ f z := le_max_left _ _
  have hb (z) : f z ≤ t := by
    apply max_le ht
    have hx : g z ≤ 1 := by
      by_cases h : z ∈ reaches D i
      · exact (Set.indicator_of_mem h _).le
      · rw [show g z = 0 from Set.indicator_of_notMem h _]
        exact zero_le_one
    exact (sub_le_self _ (charge_nonneg D μ i z)).trans (mul_le_of_le_one_right ht hx)
  have hf := bounded_integrable hm hp hb ρ
  have hc := charge_test D op μ hd i ρ
  have h1 : t * (∫ z, g z ∂ρ) - (∫ z, charge D μ i z ∂ρ) ≤ (∫ z, f z ∂ρ) := by
    rw [← integral_const_mul, ← integral_sub (hi.const_mul t) hc]
    exact integral_mono ((hi.const_mul t).sub hc) hf (fun _ => le_max_right _ _)
  have h2 : (∫ z, f z ∂ρ) ≤ t ^ 3 / 3 := by
    let G := fun r : ℝ => ρ.real {z | r ≤ f z}
    have hdcr : Antitone G := fun _ _ h =>
      measureReal_mono (fun _ hz => h.trans hz)
    have hgi : IntegrableOn G (Set.Ioc 0 t) := by
      apply bounded_integrable hdcr.measurable (fun _ => ENNReal.toReal_nonneg) (b := 1)
      intro r
      simpa only [measureReal_def, measure_univ, ENNReal.toReal_one] using
        measureReal_mono (μ := ρ) (Set.subset_univ {z | r ≤ f z})
    have hri : IntegrableOn (fun r : ℝ => (t - r)^2) (Set.Ioc 0 t) :=
      ((continuous_const.sub continuous_id).pow 2).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    rw [hf.integral_eq_integral_Ioc_meas_le (Filter.Eventually.of_forall hp)
      (Filter.Eventually.of_forall hb), ← integral_square_rev ht]
    refine setIntegral_mono_on hgi hri measurableSet_Ioc ?_
    intro r hr
    refine (measureReal_mono ?_).trans (small_charge D μ i (t - r))
    intro z hz
    have h : r ≤ t * g z - charge D μ i z :=
      (le_max_iff.mp (show r ≤ max 0 (t * g z - charge D μ i z) from hz)).resolve_left
        (not_le.mpr hr.1)
    by_cases he : z ∈ reaches D i
    · rw [show g z = 1 from Set.indicator_of_mem he _, mul_one] at h
      exact ⟨he, by linarith only [h]⟩
    · rw [show g z = 0 from Set.indicator_of_notMem he _, mul_zero] at h
      exact False.elim (by linarith only [h, hr.1, charge_nonneg D μ i z])
  change t * (∫ z, g z ∂ρ) - t ^ 3 / 3 ≤ ∫ z, charge D μ i z ∂ρ
  linarith only [h1, h2]

end LinearRate
