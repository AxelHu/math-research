import MultiplicativeConvolutions.SignedClockGroup
import MultiplicativeConvolutions.Renewal
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.WithDensity

/-! Construct and normalize the actual renewal density on the closed
signed clock group, without assuming independent delay coordinates. -/
noncomputable section
namespace MultiplicativeConvolutions.ClockHaarDensity

open MeasureTheory Set
open MultiplicativeConvolutions.SignedClockGroup
open MultiplicativeConvolutions.ActualClockRescaling
open scoped Classical ENNReal BigOperators

variable {I : Type*} {n : I→ℕ}

def delay (s : ∀ i,Fin (n i)→ℝ) (i : I) (v : clockGroup s) : ℝ := (v.val i).1

theorem continuous_delay (s : ∀ i,Fin (n i)→ℝ) (i : I) : Continuous (delay s i) :=
  continuous_fst.comp ((continuous_apply i).comp continuous_subtype_val)

variable [Fintype I]

instance clockLocallyCompact (s : ∀ i,Fin (n i)→ℝ) :
    LocallyCompactSpace (clockGroup s) := (isClosed_clockGroup s).locallyCompactSpace

def density (s : ∀ i,Fin (n i)→ℝ) (p : ∀ i,Fin (n i)→ℝ) (v : clockGroup s) : ℝ≥0∞ :=
  if ∀ i, 0 ≤ delay s i v then ENNReal.ofReal
    (∏ i, survive (p i) (clockDuration (s i)) (delay s i v)) else 0

theorem measurable_survive {J : Type*} [Fintype J] (p d : J→ℝ) :
    Measurable (survive p d) := by
  unfold survive
  exact Finset.measurable_sum _ fun j _ =>
    Measurable.ite measurableSet_Iio measurable_const measurable_const

theorem measurable_density (s : ∀ i,Fin (n i)→ℝ) (p : ∀ i,Fin (n i)→ℝ) :
    Measurable (density s p) := by
  unfold density
  apply Measurable.ite
  · rw [show {v : clockGroup s | ∀ i, 0≤delay s i v} =
        (⋂ i, (delay s i) ⁻¹' Set.Ici 0) by ext v; simp]
    exact MeasurableSet.iInter fun i => (continuous_delay s i).measurable measurableSet_Ici
  · exact (Finset.measurable_prod _ fun i _ =>
      (measurable_survive _ _).comp (continuous_delay s i).measurable).ennreal_ofReal
  · exact measurable_const

theorem survive_nonneg_le_one {J : Type*} [Fintype J] (p d : J→ℝ)
    (hp : ∀ j,0≤p j) (hp1 : ∑ j,p j=1) (x : ℝ) : 0≤survive p d x ∧ survive p d x≤1 := by
  constructor
  · exact Finset.sum_nonneg fun j _ => by split <;> simp [hp]
  · unfold survive
    rw [←hp1]
    exact Finset.sum_le_sum fun j _ => by split <;> simp [hp]

theorem density_le_one (s : ∀ i,Fin (n i)→ℝ) (p : ∀ i,Fin (n i)→ℝ)
    (hp : ∀ i j,0≤p i j) (hp1 : ∀ i,∑ j,p i j=1) (v : clockGroup s) :
    density s p v≤1 := by
  unfold density
  split
  · apply ENNReal.ofReal_le_one.mpr
    exact Finset.prod_le_one
      (fun i _ => (survive_nonneg_le_one _ _ (hp i) (hp1 i) _).1)
      (fun i _ => (survive_nonneg_le_one _ _ (hp i) (hp1 i) _).2)
  · exact zero_le _

def delayBox (s : ∀ i,Fin (n i)→ℝ) (B : ℝ) : Set (clockGroup s) :=
  Subtype.val ⁻¹' (Set.univ.pi fun _ : I => Set.Icc (0:ℝ) B ×ˢ (Set.univ : Set (ZMod 2)))

omit [Fintype I] in
theorem isCompact_delayBox (s : ∀ i,Fin (n i)→ℝ) (B : ℝ) :
    IsCompact (delayBox s B) := by
  exact (isClosed_clockGroup s).isClosedEmbedding_subtypeVal.isCompact_preimage
    (isCompact_univ_pi fun _ => isCompact_Icc.prod isCompact_univ)

theorem density_zero_outside (s : ∀ i,Fin (n i)→ℝ) (p : ∀ i,Fin (n i)→ℝ)
    (B : ℝ) (hB : ∀ i j,clockDuration (s i) j≤B)
    (v : clockGroup s) (hv : v∉delayBox s B) : density s p v=0 := by
  unfold density
  split
  next hl =>
    have hnot : ¬∀ i,delay s i v≤B := by
      intro h
      apply hv
      intro i _
      exact ⟨⟨hl i,h i⟩,trivial⟩
    push Not at hnot
    obtain ⟨i,hi⟩ := hnot
    have hz : survive (p i) (clockDuration (s i)) (delay s i v)=0 := by
      unfold survive
      exact Finset.sum_eq_zero fun j _ => if_neg (not_lt.mpr ((hB i j).trans hi.le))
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hz,ENNReal.ofReal_zero]
  next => rfl

def earlyOpen (s : ∀ i,Fin (n i)→ℝ) (a : ℝ) : Set (clockGroup s) :=
  ⋂ i, (delay s i) ⁻¹' Set.Ioo 0 a

theorem isOpen_earlyOpen (s : ∀ i,Fin (n i)→ℝ) (a : ℝ) : IsOpen (earlyOpen s a) :=
  isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (continuous_delay s i)

omit [Fintype I] in
theorem earlyOpen_nonempty (s : ∀ i,Fin (n i)→ℝ) {a : ℝ} (ha : 0<a) :
    (earlyOpen s a).Nonempty := by
  refine ⟨⟨diagonal (a/2),diagonal_mem_clockGroup s (a/2)⟩,Set.mem_iInter.mpr fun i => ?_⟩
  change 0<a/2 ∧ a/2<a
  constructor <;> linarith

theorem density_one_early (s : ∀ i,Fin (n i)→ℝ) (p : ∀ i,Fin (n i)→ℝ)
    (hp1 : ∀ i,∑ j,p i j=1) {a : ℝ} (hA : ∀ i j,a≤clockDuration (s i) j)
    (v : clockGroup s) (hv : v∈earlyOpen s a) : density s p v=1 := by
  have h (i : I) : 0<delay s i v ∧ delay s i v<a := Set.mem_iInter.mp hv i
  rw [density,if_pos fun i => (h i).1.le]
  have hs (i : I) : survive (p i) (clockDuration (s i)) (delay s i v)=1 := by
    simp only [survive,if_pos ((h i).2.trans_le (hA i _))]
    exact hp1 i
  simp [hs]

def densityMass (s : ∀ i,Fin (n i)→ℝ) (p : ∀ i,Fin (n i)→ℝ) (μ : Measure (clockGroup s)) : ℝ≥0∞ :=
  ∫⁻ v,density s p v ∂μ

theorem densityMass_pos (s : ∀ i,Fin (n i)→ℝ) (p : ∀ i,Fin (n i)→ℝ)
    (hp1 : ∀ i,∑ j,p i j=1) {a : ℝ} (ha : 0<a) (hA : ∀ i j,a≤clockDuration (s i) j)
    (μ : Measure (clockGroup s)) [μ.IsAddHaarMeasure] : 0<densityMass s p μ := by
  have ho := isOpen_earlyOpen s a
  have hl : ∫⁻ v,(earlyOpen s a).indicator (fun _ => (1:ℝ≥0∞)) v ∂μ ≤ densityMass s p μ := by
    apply lintegral_mono
    intro v
    by_cases hv : v∈earlyOpen s a
    · rw [Set.indicator_of_mem hv,density_one_early s p hp1 hA v hv]
    · simp [Set.indicator_of_notMem hv]
  rw [lintegral_indicator_const ho.measurableSet,one_mul] at hl
  exact (ho.measure_pos μ (earlyOpen_nonempty s ha)).trans_le hl

theorem densityMass_finite (s : ∀ i,Fin (n i)→ℝ) (p : ∀ i,Fin (n i)→ℝ)
    (hp : ∀ i j,0≤p i j) (hp1 : ∀ i,∑ j,p i j=1)
    {B : ℝ} (hB : ∀ i j,clockDuration (s i) j≤B)
    (μ : Measure (clockGroup s)) [μ.IsAddHaarMeasure] : densityMass s p μ<⊤ := by
  have hk := isCompact_delayBox s B
  have hu : densityMass s p μ ≤ ∫⁻ v,(delayBox s B).indicator (fun _ => (1:ℝ≥0∞)) v ∂μ := by
    apply lintegral_mono
    intro v
    by_cases hv : v∈delayBox s B
    · rw [Set.indicator_of_mem hv]; exact density_le_one s p hp hp1 v
    · simp [density_zero_outside s p B hB v hv,Set.indicator_of_notMem hv]
  rw [lintegral_indicator_const hk.measurableSet,one_mul] at hu
  exact hu.trans_lt hk.measure_lt_top

def normalized (s : ∀ i,Fin (n i)→ℝ) (p : ∀ i,Fin (n i)→ℝ) (μ : Measure (clockGroup s)) :
    Measure (clockGroup s) :=
  (densityMass s p μ)⁻¹ • μ.withDensity (density s p)

theorem normalized_probability (s : ∀ i,Fin (n i)→ℝ) (p : ∀ i,Fin (n i)→ℝ)
    (hp : ∀ i j,0≤p i j) (hp1 : ∀ i,∑ j,p i j=1)
    {a B : ℝ} (ha : 0<a) (hA : ∀ i j,a≤clockDuration (s i) j)
    (hB : ∀ i j,clockDuration (s i) j≤B)
    (μ : Measure (clockGroup s)) [μ.IsAddHaarMeasure] :
    IsProbabilityMeasure (normalized s p μ) := by
  constructor
  rw [normalized,Measure.smul_apply,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    smul_eq_mul,←densityMass]
  exact ENNReal.inv_mul_cancel (densityMass_pos s p hp1 ha hA μ).ne'
    (densityMass_finite s p hp hp1 hB μ).ne

def canonicalHaar (s : ∀ i,Fin (n i)→ℝ) : Measure (clockGroup s) := Measure.addHaar

instance canonicalHaar_isHaar (s : ∀ i,Fin (n i)→ℝ) : (canonicalHaar s).IsAddHaarMeasure :=
  inferInstanceAs ((Measure.addHaar : Measure (clockGroup s)).IsAddHaarMeasure)

end MultiplicativeConvolutions.ClockHaarDensity
