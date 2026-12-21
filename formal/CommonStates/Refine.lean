import CommonStates.Readout

/-!
# Minimal coincidence implies uniqueness

A split of a positive state would lower the probability of agreement under
the independent law. We use only the binary test of one component.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal
noncomputable section

namespace CommonStates

universe u v w z

variable {X : Type u} {Y : Type v} {S : Type w} {T : Type z}
variable [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace S] [MeasurableSpace T]


theorem Experiment.cross_mass {Ω : Type u} [MeasurableSpace Ω]
    [MeasurableSingletonClass S] (e : Experiment Ω S) (s t : S) :
    e.q.real ((e.left ⁻¹' {s}) ∩ (e.right ⁻¹' {t})) = e.mass s * e.mass t := by
  have hi := e.independent.measure_inter_preimage_eq_mul {s} {t}
    (measurableSet_singleton s) (measurableSet_singleton t)
  rw [measureReal_def, hi, ENNReal.toReal_mul]
  change e.q.real (e.left ⁻¹' {s}) * e.q.real (e.right ⁻¹' {t}) = _
  rw [e.sameLeft, e.sameRight]
  rfl

namespace Readout

variable {p : Measure (X × Y)}

theorem measurableEq_pair [MeasurableEq S] [MeasurableEq T] :
    MeasurableEq (S × T) := by
  constructor
  have h : Set.diagonal (S × T) =
      {x : (S × T) × (S × T) | x.1.1 = x.2.1} ∩
      {x : (S × T) × (S × T) | x.1.2 = x.2.2} := by
    ext x
    exact Prod.ext_iff
  rw [h]
  exact (measurableSet_eq_fun measurable_fst.fst measurable_snd.fst).inter
    (measurableSet_eq_fun measurable_fst.snd measurable_snd.snd)

variable [IsProbabilityMeasure p]

theorem IsMinimal.no_loss {a u : Readout p Codes} (ha : a.IsMinimal)
    (hu : u.diagonal ⊆ a.diagonal) :
    (p.fst.prod p.snd).real (a.diagonal \ u.diagonal) ≤ 0 := by
  rw [measureReal_diff hu u.measurable_diagonal]
  exact sub_nonpos.mpr (ha u)

theorem IsMinimal.unique {a : Readout p Codes} (ha : a.IsMinimal)
    [MeasurableSingletonClass S] (b : Readout p S) {c : Codes} {s t : S}
    (hs : (c, s) ∈ Joint.atoms p (a.pair b).left)
    (ht : (c, t) ∈ Joint.atoms p (a.pair b).left) : s = t := by
  classical
  by_contra hst
  let test := fun r : S => if r = s then (fun _ : ℕ => 1 : Codes) else (fun _ => 0)
  have hm : Measurable test :=
    Measurable.ite (measurableSet_singleton s) measurable_const measurable_const
  let f := fun n : ℕ => if n = 0 then a else b.comp test hm
  have h₀ : (gather f).diagonal ⊆ a.diagonal := by
    simpa only [f, if_true] using gather_subset f 0
  have h₁ : (gather f).diagonal ⊆ (b.comp test hm).diagonal := by
    simpa only [f, one_ne_zero, if_false] using gather_subset f 1
  let e := Joint.experiment p (a.pair b).mLeft (a.pair b).mRight (a.pair b).agree
  have hcross : (e.left ⁻¹' {(c, s)}) ∩ (e.right ⁻¹' {(c, t)}) ⊆
      a.diagonal \ (gather f).diagonal := by
    rintro x ⟨hl, hr⟩
    change (a.left x.1, b.left x.1) = (c, s) at hl
    change (a.right x.2, b.right x.2) = (c, t) at hr
    obtain ⟨hlc, hls⟩ := Prod.mk.inj hl
    obtain ⟨hrc, hrt⟩ := Prod.mk.inj hr
    refine ⟨hlc.trans hrc.symm, fun hx => ?_⟩
    have hz : test (b.left x.1) = test (b.right x.2) := h₁ hx
    simpa [test, hls, hrt, Ne.symm hst] using congrFun hz 0
  have hle : e.q.real ((e.left ⁻¹' {(c, s)}) ∩ (e.right ⁻¹' {(c, t)})) ≤ 0 :=
    (measureReal_mono hcross).trans (ha.no_loss h₀)
  rw [e.cross_mass] at hle
  exact (not_lt.mpr hle) (mul_pos hs ht)

end Readout

end CommonStates
