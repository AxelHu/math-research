import RankTwoDynamics.FanLattice
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! The rank and both operations are measurable. A Lebesgue interval
gives any prescribed amount of diffuse internal mass. -/

noncomputable section

namespace LinearRate.RankTwo.Fan

open AnalyticSpectrum.Uncross MeasureTheory
open scoped ENNReal

instance : MeasurableSpace Fan := MeasurableSpace.comap val inferInstance

theorem lift_measurable : Measurable mk := by
  apply measurable_comap_iff.mpr
  exact measurable_id

theorem val_measurable : Measurable val := comap_measurable val

theorem val_inj : Function.Injective val := by
  rintro ⟨x⟩ ⟨y⟩ (he : x = y)
  rw [he]

theorem measurable_eq {Y : Type*} [MeasurableSpace Y] {f g : Y → Fan}
    (hf : Measurable f) (hg : Measurable g) : MeasurableSet {z | f z = g z} := by
  simpa only [Function.comp_apply, val_inj.eq_iff] using
    measurableSet_eq_fun (val_measurable.comp hf) (val_measurable.comp hg)

theorem measurable_le {Y : Type*} [MeasurableSpace Y] {f g : Y → Fan}
    (hf : Measurable f) (hg : Measurable g) : MeasurableSet {z | f z ≤ g z} := by
  simp only [le_iff, Set.setOf_or]
  exact (measurable_eq hf measurable_const).union
    ((measurable_eq hg measurable_const).union (measurable_eq hf hg))

theorem hd : Measurable D.dim := by
  change Measurable level
  unfold level
  exact Measurable.ite (measurable_eq measurable_id measurable_const) measurable_const
    (Measurable.ite (measurable_eq measurable_id measurable_const) measurable_const measurable_const)

theorem op : Operations Fan := by
  constructor
  · change Measurable (fun z : Fan × Fan => meet z.1 z.2)
    unfold meet
    exact Measurable.ite (measurable_le measurable_fst measurable_snd) measurable_fst
      (Measurable.ite (measurable_le measurable_snd measurable_fst) measurable_snd measurable_const)
  change Measurable (fun z : Fan × Fan => join z.1 z.2)
  unfold join
  exact Measurable.ite (measurable_le measurable_fst measurable_snd) measurable_snd
    (Measurable.ite (measurable_le measurable_snd measurable_fst) measurable_fst measurable_const)

theorem interval_inside (r : ℝ) : Set.Icc 2 (2+r) ⊆ mk ⁻¹' interiorSet D := by
  intro z hz
  apply inside
  · intro he
    have hz' : z = 0 := congrArg val he
    linarith only [hz',hz.1]
  intro he
  have hz' : z = 1 := congrArg val he
  linarith only [hz',hz.1]

def dust (r : ℝ) : Measure Fan := (volume.restrict (Set.Icc 2 (2+r))).map mk

theorem dust_full (r : ℝ) : dust r Set.univ = ENNReal.ofReal r := by
  rw [dust, Measure.map_apply lift_measurable MeasurableSet.univ, Set.preimage_univ,
    Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc]
  ring_nf

theorem dust_inside (r : ℝ) : dust r (interiorSet D) = ENNReal.ofReal r := by
  have hh := interior_measurable D hd
  rw [dust, Measure.map_apply lift_measurable hh, Measure.restrict_apply (lift_measurable hh),
    Set.inter_eq_self_of_subset_right (interval_inside r), Real.volume_Icc]
  ring_nf

theorem dust_point (r : ℝ) (x : Fan) : dust r {x} = 0 := by
  haveI := D.measurable_singletons (D.measurable_crossings op hd) hd
  rw [dust, Measure.map_apply lift_measurable (measurableSet_singleton x),
    Measure.restrict_apply (lift_measurable (measurableSet_singleton x))]
  exact measure_mono_null (show (mk ⁻¹' {x}) ∩ Set.Icc 2 (2+r) ⊆ {x.val} from
    fun _ hz => congrArg val (show mk _ = x from hz.1)) (measure_singleton _)

theorem diffuse_law {r : ℝ} (hr : 0 ≤ r) (hu : r ≤ 1) :
    ∃ μ : ProbabilityMeasure Fan, internal D μ = r ∧ Diffuse μ D := by
  haveI := D.measurable_singletons (D.measurable_crossings op hd) hd
  let ρ := dust r + ENNReal.ofReal (1-r) • Measure.dirac hi
  have hp : IsProbabilityMeasure ρ := by
    constructor
    unfold ρ
    rw [Measure.add_apply, dust_full, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one,
      ← ENNReal.ofReal_add hr (sub_nonneg.mpr hu), add_sub_cancel, ENNReal.ofReal_one]
  have hh : hi ∉ interiorSet D := fun hz => lt_irrefl _ hz.2
  refine ⟨⟨ρ,hp⟩, ?_, ?_⟩
  · change (ρ (interiorSet D)).toReal = r
    unfold ρ
    rw [Measure.add_apply, dust_inside, Measure.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (interior_measurable D hd), Set.indicator_of_notMem hh, mul_zero,
      add_zero, ENNReal.toReal_ofReal hr]
  intro x hx
  change (ρ {x}).toReal = 0
  have hne : hi ∉ ({x} : Set Fan) := fun he => hh ((show hi = x from he).symm ▸ hx)
  unfold ρ
  rw [Measure.add_apply, dust_point, Measure.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ (measurableSet_singleton x), Set.indicator_of_notMem hne, mul_zero,
    add_zero, ENNReal.toReal_zero]

end LinearRate.RankTwo.Fan
