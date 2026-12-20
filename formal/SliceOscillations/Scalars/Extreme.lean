import SliceOscillations.Scalars.Scales

/-! Each admitted scale gives one ergodic law, and ergodicity forces
a unique scale. Different scales are separated by the ratio at time zero. -/

noncomputable section
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
namespace SliceOscillations.Scalars.Extreme

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Paths Tracks Stationary Proportions Scales Visits.LocalControl

def fibre (c : ℝ) := Stationary.base.map (draw c)

instance probability (c : ℝ) : IsProbabilityMeasure (fibre c) :=
  isProbabilityMeasure_map (measurable_draw _).aemeasurable

theorem ergodic (c : ℝ) : Ergodic (move 1) (fibre c) := by
  have a : Ergodic (turn 1) Stationary.base := by
    have e : turn 1 = fun x : Torus => x + Rotation.shift := by
      funext x
      simp only [turn,one_smul]
    rw [e]
    exact Rotation.ergodic.smul_measure _
  have m : MeasurePreserving (draw c) Stationary.base (fibre c) := ⟨measurable_draw _,rfl⟩
  exact m.ergodic_of_ergodic_semiconj a (continuous_move _).measurable
    (fun x => (move_draw c x 1).symm)

theorem scale (c : ℝ) : ∀ᵐ p ∂fibre c, ratio p = c := by
  have b : MeasurableSet {p | ratio p = c} := measurableSet_eq_fun measurable_ratio measurable_const
  refine (ae_map_iff (measurable_draw c).aemeasurable b).mpr ?_
  filter_upwards [Stationary.lift_ae Distribution.LengthLaw.pos] with x h
  exact Proportions.read h _

theorem distinguish {a b : ℝ} (e : fibre a = fibre b) : a = b := by
  have p := scale a
  rw [e] at p
  obtain ⟨_,h,g⟩ := (p.and (scale b)).exists
  exact h.symm.trans g

theorem on_hull {X : Set Space} (h : IsClosed X) {c : ℝ} (m : c ∈ allowed X) :
    On X (fibre c) := by
  refine ⟨(ergodic c).toMeasurePreserving,?_⟩
  exact (ae_map_iff (measurable_draw c).aemeasurable h.measurableSet).mpr m.2

variable {x : Torus} {y : ℝ} {μ : Measure Space} [IsProbabilityMeasure μ]

theorem classification (h : Admissible (e x) y) (a : On (Order.actual x y) μ) :
    Ergodic (move 1) μ ↔ ∃! c, c ∈ allowed (Order.actual x y) ∧ fibre c = μ := by
  refine ⟨fun t => ?_,?_⟩
  · have l := Proportions.law h a
    have q : ratio ∘ move 1 =ᵐ[μ] ratio := l.mono fun p hp => hp.2.2 1
    obtain ⟨c,b⟩ := t.ae_eq_const_of_ae_eq_comp_ae measurable_ratio.aestronglyMeasurable q
    have e : fibre c = μ := by
      refine (Unique.determined a.1 (measurable_draw c) ?_).symm
      filter_upwards [l,b] with p u w
      exact (show ratio p = c from w) ▸ u.2.1
    obtain ⟨p,g,r⟩ := (l.and b).exists
    have mem : c ∈ Icc (0:ℝ) 1 := (show ratio p = c from r) ▸ g.1
    have inside : ∀ᵐ p ∂fibre c, p ∈ Order.actual x y := by rw [e]; exact a.2
    exact ⟨c,⟨⟨mem,ae_of_ae_map (measurable_draw c).aemeasurable inside⟩,e⟩,
      fun _ m => distinguish (m.2.trans e.symm)⟩
  rintro ⟨c,⟨_,e⟩,_⟩
  exact e ▸ ergodic c

end SliceOscillations.Scalars.Extreme
