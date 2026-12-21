import Mathlib

/-! Singular mass of a weakly continuous family. The reference law can be
any outer regular σ-finite measure. The covering test uses arbitrarily small
open sets with mass strictly larger than each rational below the target. -/

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace CriticalPartners.Parameters

variable {Y : Type*} [MeasurableSpace Y] [TopologicalSpace Y]
  [OpensMeasurableSpace Y]

theorem small_open_lower (μ ν : Measure Y) [IsFiniteMeasure μ]
    [μ.HaveLebesgueDecomposition ν]
    (r : ℝ≥0∞) (h : ∀ n : ℕ, ∃ O : Set Y, IsOpen O ∧ ν O < 2⁻¹ ^ n ∧ r < μ O) :
    r ≤ μ.singularPart ν univ := by
  choose O ho hν hμ using h
  have hnull : ν (limsup O atTop) = 0 := by
    apply measure_limsup_atTop_eq_zero
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun n => (hν n).le)
    rw [ENNReal.tsum_geometric_two]
    exact ENNReal.top_ne_ofNat.symm
  let T (n : ℕ) := ⋃ i ≥ n, O i
  have ht (n) : MeasurableSet (T n) :=
    (isOpen_iUnion fun i => isOpen_iUnion fun _ => ho i).measurableSet
  have ha : Antitone T := by
    intro i j hij x hx
    obtain ⟨k, hkj, hk⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨k, hij.trans hkj, hk⟩
  have hs : limsup O atTop = ⋂ n, T n := by
    simp only [limsup_eq_iInf_iSup_of_nat, iInf_eq_iInter, iSup_eq_iUnion, T]
  have hr : r ≤ μ (limsup O atTop) := by
    rw [hs, ha.measure_iInter (fun n => (ht n).nullMeasurableSet)
      ⟨0, measure_ne_top _ _⟩]
    refine le_iInf fun n => (hμ n).le.trans (measure_mono ?_)
    exact fun x hx => mem_iUnion₂.mpr ⟨n, le_rfl, hx⟩
  have hw := withDensity_absolutelyContinuous ν (μ.rnDeriv ν) hnull
  calc
    r ≤ μ (limsup O atTop) := hr
    _ = μ.singularPart ν (limsup O atTop) := by
      simpa only [Measure.add_apply, hw, add_zero] using
        (congrArg (fun m : Measure Y => m (limsup O atTop))
          (μ.singularPart_add_rnDeriv ν)).symm
    _ ≤ _ := measure_mono (subset_univ _)

omit [OpensMeasurableSpace Y] in
theorem small_open_upper (μ ν : Measure Y) [Measure.OuterRegular ν]
    {r : ℝ≥0∞} (hr : r < μ.singularPart ν univ) (n : ℕ) :
    ∃ O : Set Y, IsOpen O ∧ ν O < 2⁻¹ ^ n ∧ r < μ O := by
  obtain ⟨s, hs, hν, hμ⟩ := (μ.mutuallySingular_singularPart ν).symm
  have hmass := measure_add_measure_compl (μ := μ.singularPart ν) hs
  rw [hμ, add_zero] at hmass
  have hn : ν s < 2⁻¹ ^ n := by
    rw [hν]
    exact pos_iff_ne_zero.mpr (pow_ne_zero n
      (ENNReal.inv_ne_zero.mpr ENNReal.top_ne_ofNat.symm))
  obtain ⟨O, hso, ho, hsmall⟩ := s.exists_isOpen_lt_of_lt _ hn
  refine ⟨O, ho, hsmall, hr.trans_le ?_⟩
  rw [← hmass]
  exact (measure_mono hso).trans (Measure.singularPart_le μ ν O)

variable [HasOuterApproxClosed Y] {X : Type*} [TopologicalSpace X]

theorem singular_mass_superlevel (f : X → ProbabilityMeasure Y) (hf : Continuous f)
    (ν : Measure Y) [Measure.OuterRegular ν] [SigmaFinite ν] (c : ℝ≥0∞) :
    IsGδ {x | c ≤ (f x : Measure Y).singularPart ν univ} := by
  let toE (q : ℚ) := (↑(q : ℝ).toNNReal : ℝ≥0∞)
  let G (q : ℚ) (n : ℕ) := {x | ∃ O : Set Y, IsOpen O ∧ ν O < 2⁻¹ ^ n ∧
      toE q < (f x : Measure Y) O}
  have heq : {x | c ≤ (f x : Measure Y).singularPart ν univ} =
      ⋂ q : {q : ℚ // toE q < c}, ⋂ n, G q n := by
    ext x
    simp only [mem_setOf_eq, mem_iInter]
    constructor
    · exact fun hc q => small_open_upper _ _ (q.property.trans_le hc)
    · intro h
      by_contra! hlt
      obtain ⟨q, _, hq, hqc⟩ := ENNReal.lt_iff_exists_rat_btwn.mp hlt
      exact hq.not_ge (small_open_lower _ _ (toE q) (h ⟨q, hqc⟩))
  rw [heq]
  refine IsGδ.iInter fun q => IsGδ.iInter_of_isOpen fun n => ?_
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨O, ho, hν, hr⟩
  have ht := ProbabilityMeasure.le_liminf_measure_open_of_tendsto (hf.tendsto x) ho
  filter_upwards [eventually_lt_of_lt_liminf (hr.trans_le ht)] with y hy
  exact ⟨O, ho, hν, hy⟩

end CriticalPartners.Parameters
