import CommonStates.Counts
import CommonStates.Extremal
import CutOverlaps.JunctionLocalization
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv

/-! An upper bound on a density from domination of measures. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Touch

variable {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {m w u : ℝ}

theorem bound (pm : 0 ≤ m) (dom : μ ≤ ENNReal.ofReal m • ν) :
    ∀ᵐ x ∂ν, (μ.rnDeriv ν x).toReal ≤ m := by
  apply ae_le_of_forall_setIntegral_le Measure.integrable_toReal_rnDeriv (integrable_const m)
  intro U _ _
  rw [Measure.setIntegral_toReal_rnDeriv (Measure.absolutelyContinuous_of_le_smul dom),
    setIntegral_const,smul_eq_mul,mul_comm]
  have c : ENNReal.ofReal m * ν U ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top ν _)
  simpa only [Measure.real,ENNReal.toReal_mul,ENNReal.toReal_ofReal pm] using
    ENNReal.toReal_mono c (show μ U ≤ ENNReal.ofReal m * ν U from dom U)

theorem sup (pm : 0 ≤ m) (dom : μ ≤ ENNReal.ofReal m • ν) :
    eLpNorm (fun x => (μ.rnDeriv ν x).toReal) ∞ ν ≤ ENNReal.ofReal m := by
  rw [eLpNorm_exponent_top]
  apply eLpNormEssSup_le_of_ae_enorm_bound
  filter_upwards [bound pm dom] with x hx
  rw [Real.enorm_of_nonneg ENNReal.toReal_nonneg]
  exact ENNReal.ofReal_le_ofReal hx

end CutOverlaps.History.Junction.Touch
end

/-! Transporting a path to the two half-lines preserves its actual common states. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Touch

variable {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {m w u : ℝ}
variable {A : Type*} [MeasurableSpace A] (p : Law A)
open CommonStates.Process CommonStates.Readout

theorem split :
    (joint p.μ 0).map (cut 0) = p.pair.fst.prod p.pair.snd := by
  have z : cut 0 ∘ splice 0 =
      (Prod.map past future : Path A × Path A → Stream A × Stream A) := by
    funext u
    apply Prod.ext <;> funext i
    · change splice 0 u (-(i:ℤ)-1) = u.1 (-(i:ℤ)-1)
      simp [splice,show -(i:ℤ)-1 < 0 by omega]
    change splice 0 u (0+i) = u.2 (0+i)
    simp [splice]
  rw [joint,Measure.map_map (m_cut _) (measurable_splice _),z,
    ←Measure.map_prod_map p.μ p.μ past_m future_m,Law.pair,Measure.fst,Measure.snd,
    Measure.map_map measurable_fst (m_cut _),Measure.map_map measurable_snd (m_cut _)]
  rfl

theorem atoms : CommonStates.Joint.atoms p.pair (greatest p.pair).left = p.active := by
  ext s
  have h : p.pair ((greatest p.pair).level s) = p.μ (p.cell s) :=
    Measure.map_apply (m_cut _) ((greatest p.pair).measurable_level s)
  change 0 < (p.pair ((greatest p.pair).level s)).toReal ↔ p.μ (p.cell s) ≠ 0
  rw [h]
  exact ⟨fun a b => by simp [b] at a,fun a => ENNReal.toReal_pos a (measure_ne_top _ _)⟩

theorem number : stateCount p.pair = Measure.count p.active := by
  rw [stateCount,atoms]

theorem finite {r : ℝ≥0∞} (hr : r ≠ ∞) (h : stateCount p.pair ≤ r) :
    p.active.Finite ∧ (p.active.ncard:ℝ) ≤ r.toReal := by
  rw [number] at h
  have fin : p.active.Finite := by
    by_contra bad
    rw [Measure.count_apply_infinite bad] at h
    exact hr (top_le_iff.mp h)
  refine ⟨fin,?_⟩
  rw [Measure.count_apply_finite _ fin] at h
  simpa only [ENNReal.toReal_natCast,ncard_eq_toFinset_card _ fin] using ENNReal.toReal_mono hr h

end CutOverlaps.History.Junction.Touch
end

/-! One-sided discrepancies control both signs of a density error. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Touch

variable {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {m w u : ℝ}

theorem distance (ac : μ ≪ ν)
    (tv : ∀ S, MeasurableSet S → μ.real S ≤ ν.real S + 2*w) :
    ∫ x, |(μ.rnDeriv ν x).toReal-1| ∂ν ≤ 4*w := by
  let f := fun x => (μ.rnDeriv ν x).toReal - 1
  have fi : Integrable f ν := Measure.integrable_toReal_rnDeriv.sub (integrable_const _)
  have area (U : Set Ω) : ∫ x in U, f x ∂ν = μ.real U - ν.real U := by
    unfold f
    rw [integral_sub Measure.integrable_toReal_rnDeriv.integrableOn (integrable_const _),
      Measure.setIntegral_toReal_rnDeriv ac,setIntegral_const,smul_eq_mul,mul_one]
  have eq : ∫ x, f x ∂ν = 0 := by simpa using area univ
  let U := {x | 1 ≤ (μ.rnDeriv ν x).toReal}
  have mu : MeasurableSet U := measurableSet_le measurable_const (μ.measurable_rnDeriv ν).ennreal_toReal
  have point (x : Ω) : |(μ.rnDeriv ν x).toReal-1| = 2 * U.indicator f x - f x := by
    by_cases h : x ∈ U
    · rw [indicator_of_mem h,abs_of_nonneg (sub_nonneg.mpr h)]
      unfold f
      ring
    rw [indicator_of_notMem h,abs_of_neg (sub_neg.mpr (lt_of_not_ge h))]
    simp [f]
  simp_rw [point]
  rw [integral_sub ((fi.indicator mu).const_mul _) fi,integral_const_mul,
    integral_indicator mu,area,eq]
  linarith only [tv U mu]

end CutOverlaps.History.Junction.Touch
end

/-! A density ceiling bounds the actual number of positive path states. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Touch

variable {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {m w u : ℝ}
variable {A : Type*} [MeasurableSpace A] (p : Law A)
open CommonStates.Process CommonStates.Readout

theorem count (pm : 0 ≤ m) (dom : p.μ ≤ ENNReal.ofReal m • joint p.μ 0) :
    p.active.Finite ∧ (p.active.ncard:ℝ) ≤ m := by
  have pair : p.pair ≤ ENNReal.ofReal m • p.pair.fst.prod p.pair.snd := by
    have h := Measure.map_mono dom (m_cut 0)
    rwa [Measure.map_smul,split] at h
  have h := finite p ENNReal.ofReal_ne_top ((state_sup p.domination).trans (sup pm pair))
  rwa [ENNReal.toReal_ofReal pm] at h

end CutOverlaps.History.Junction.Touch
end

/-! The actual likelihood ratio is unchanged by displaying the two half-lines. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Touch

variable {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {m w u : ℝ}
variable {A : Type*} [MeasurableSpace A] (p : Law A)
open CommonStates.Process CommonStates.Readout

def display : Path A ≃ᵐ Stream A × Stream A :=
  ⟨⟨cut 0,sew,sew_cut,cut_sew⟩,m_cut _,sew_m⟩

theorem identity :
    (fun x => p.pair.rnDeriv (p.pair.fst.prod p.pair.snd) (cut 0 x)) =ᵐ[joint p.μ 0]
      p.μ.rnDeriv (joint p.μ 0) := by
  rw [←split]
  exact display.measurableEmbedding.rnDeriv_map p.μ (joint p.μ 0)

end CutOverlaps.History.Junction.Touch
end

/-! Subquadratic estimates for a family with diverging density ceilings. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Touch

variable {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {m w u : ℝ}

theorem difference (pm : 1 ≤ m) (pw : 0 < w) (bw : w ≤ 1)
    (dom : μ ≤ ENNReal.ofReal (m/w) • ν)
    (tv : ∀ S, MeasurableSet S → μ.real S ≤ ν.real S + 2*w)
    (lo : 1 ≤ u) (_hi : u < 2) :
    ∫ x, |(μ.rnDeriv ν x).toReal-1|^u ∂ν ≤ 4 * m^(u-1) * w^(2-u) := by
  have pm' := zero_lt_one.trans_le pm
  let C := (m/w)^(u-1)
  have cp : 0 ≤ C := by unfold C; positivity
  have upper := bound (by positivity) dom
  have ceiling : 1 ≤ m/w := (one_le_div pw).mpr (bw.trans pm)
  have fi : Integrable (fun x => |(μ.rnDeriv ν x).toReal-1|) ν :=
    (Measure.integrable_toReal_rnDeriv.sub (integrable_const _)).abs
  calc
    _ ≤ ∫ x, C * |(μ.rnDeriv ν x).toReal-1| ∂ν := by
      apply integral_mono_of_nonneg (Eventually.of_forall fun x => by positivity) (fi.const_mul _)
      filter_upwards [upper] with x hx
      have le : |(μ.rnDeriv ν x).toReal-1| ≤ m/w := by
        rw [abs_le]
        constructor <;> linarith only [hx,ceiling,ENNReal.toReal_nonneg (a := μ.rnDeriv ν x)]
      conv_lhs => rw [show u = u-1+1 by ring,Real.rpow_add' (abs_nonneg _) (by linarith only [lo]),Real.rpow_one]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (abs_nonneg _) le (sub_nonneg.mpr lo))
        (abs_nonneg _)
    _ ≤ C * (4*w) := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (distance (Measure.absolutelyContinuous_of_le_smul dom) tv) cp
    _ = _ := by
      unfold C
      rw [Real.div_rpow pm'.le pw.le,show 2-u = 1-(u-1) by ring,Real.rpow_sub pw 1 (u-1),Real.rpow_one]
      ring

end CutOverlaps.History.Junction.Touch
end

/-! Moment and weak-tail estimates on the original stationary law. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Touch

variable {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {m w u : ℝ}
variable {A : Type*} [MeasurableSpace A] (p : Law A)
open CommonStates.Process CommonStates.Readout

def h (x : Path A) := (p.μ.rnDeriv (joint p.μ 0) x).toReal

def stat (t : ℝ) := t^2 * (joint p.μ 0).real {x | t < h p x}

theorem moment (hu : 2 ≤ u) :
    Measure.count p.active ≤
      (∫⁻ x, (p.μ.rnDeriv (joint p.μ 0) x)^u ∂joint p.μ 0) ^ (1/(u-1)) := by
  rw [←number]
  apply (state_moment p.domination hu).trans_eq
  congr 1
  rw [←split,lintegral_map ((p.pair.measurable_rnDeriv _).pow_const _) (m_cut _),split]
  exact lintegral_congr_ae ((identity p).mono fun _ hx => congrArg (fun v : ℝ≥0∞ => v^u) hx)

theorem norms (r : ℝ≥0∞) :
    eLpNorm (fun x => (p.pair.rnDeriv (p.pair.fst.prod p.pair.snd) x).toReal)
      r (p.pair.fst.prod p.pair.snd) = eLpNorm (h p) r (joint p.μ 0) := by
  rw [←split,eLpNorm_map_measure (p.pair.measurable_rnDeriv _).ennreal_toReal.aestronglyMeasurable
    (m_cut _).aemeasurable,split]
  exact eLpNorm_congr_ae ((identity p).mono fun _ hx => congrArg ENNReal.toReal hx)

theorem endpoint :
    Measure.count p.active ≤ eLpNorm (h p) ∞ (joint p.μ 0) := by
  rw [←number,←norms]
  exact state_sup p.domination

theorem tail (t : ℝ) :
    t^2 * (p.pair.fst.prod p.pair.snd).real
      {x | t < (p.pair.rnDeriv (p.pair.fst.prod p.pair.snd) x).toReal} = stat p t := by
  unfold stat Measure.real
  rw [←split,Measure.map_apply (m_cut _) (measurableSet_lt measurable_const
    (p.pair.measurable_rnDeriv _).ennreal_toReal),split]
  congr 2
  apply measure_congr
  filter_upwards [identity p] with x hx
  apply propext
  change t < (p.pair.rnDeriv (p.pair.fst.prod p.pair.snd) (cut 0 x)).toReal ↔ t < h p x
  change p.pair.rnDeriv (p.pair.fst.prod p.pair.snd) (cut 0 x) = _ at hx
  rw [hx]
  rfl

end CutOverlaps.History.Junction.Touch
end

/-! The strict weak second moment threshold forces finite positive state space. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Touch

variable {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {m w u : ℝ}
variable {A : Type*} [MeasurableSpace A] (p : Law A)
open CommonStates.Process CommonStates.Readout

theorem frequent (inf : p.active.Infinite) {c : ℝ} (hc : c < 1/4) :
    ∃ᶠ t in atTop, c < stat p t := by
  have eq : stateCount p.pair = ∞ := (number p).trans (Measure.count_apply_infinite inf)
  exact (infinite_tail p.domination eq hc).mono fun t ht => ht.trans_eq (tail p t)

theorem finite_of_quarter (bdd : IsBoundedUnder (· ≤ ·) atTop (stat p))
    (low : limsup (stat p) atTop < 1/4) : p.active.Finite := by
  by_contra inf
  apply low.not_ge
  exact (le_limsup_iff (isCoboundedUnder_le_of_eventually_le atTop
    (Eventually.of_forall (fun t => mul_nonneg (sq_nonneg t) measureReal_nonneg))) bdd).mpr
    (fun _ => frequent p inf)

theorem finite_of_ceiling (live : MemLp (h p) ∞ (joint p.μ 0)) :
    p.active.Finite ∧ (p.active.ncard:ℝ) ≤ (eLpNorm (h p) ∞ (joint p.μ 0)).toReal :=
  finite p live.2.ne ((state_sup p.domination).trans_eq (norms p ∞))

end CutOverlaps.History.Junction.Touch
end

/-! Equality of the square integral gives a finite ceiling without any lower bound on state weights. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Touch

variable {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {m w u : ℝ}
variable {A : Type*} [MeasurableSpace A] (p : Law A)
open CommonStates.Process CommonStates.Readout

def experiment := CommonStates.Joint.experiment p.pair (greatest p.pair).mLeft
  (greatest p.pair).mRight (greatest p.pair).agree

def density := (experiment p).rn p.domination

theorem norm_square (good : MemLp (h p) 2 (joint p.μ 0)) :
    MemLp (density p).h 2 (experiment p).q := by
  refine ⟨(density p).integrable.aestronglyMeasurable,?_⟩
  exact (norms p 2).trans_lt good.2

theorem energy :
    (density p).energy = ∫ x, h p x ^ 2 ∂joint p.μ 0 := by
  change (∫ x, (p.pair.rnDeriv (p.pair.fst.prod p.pair.snd) x).toReal ^ 2
    ∂p.pair.fst.prod p.pair.snd) = _
  rw [←split,integral_map (m_cut _).aemeasurable
    ((p.pair.measurable_rnDeriv _).ennreal_toReal.pow_const 2).aestronglyMeasurable,split]
  exact integral_congr_ae ((identity p).mono fun _ hx => congrArg (fun v : ℝ≥0∞ => v.toReal ^ 2) hx)

theorem bounded_of_energy (good : MemLp (h p) 2 (joint p.μ 0))
    (sharp : ∫ x, h p x ^ 2 ∂joint p.μ 0 = (p.active.ncard:ℝ)) :
    MemLp (h p) ∞ (joint p.μ 0) := by
  have eq : (experiment p).positive = p.active := atoms p
  have tight : (density p).energy = ((experiment p).positive.ncard:ℝ) := by
    rw [eq,energy,sharp]
  have b := (density p).memLp_top_of_energy_eq (norm_square p good) tight
  refine ⟨good.1,?_⟩
  rw [←norms]
  exact b.2

end CutOverlaps.History.Junction.Touch
end
