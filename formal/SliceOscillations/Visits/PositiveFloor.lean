import SliceOscillations.Visits.ZeroBoxes

/-! The lower bound for the angular test depends only on the number of
coordinates, the direction and the tolerance. Compactness removes the lag tuple. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Visits.PositiveFloor

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Distribution Orbit Orbit.VanishingWindows ZeroBoxes

local instance circleMeas : MeasurableSpace Circle := borel Circle
local instance circleBorel : BorelSpace Circle := ⟨rfl⟩

variable {d : ℕ}

def shifts (l : Fin d → ℕ) (j : Fin d) := l j • Rotation.shift

theorem lower {U : Set Torus} (a : IsOpen U) (l : Fin d → ℕ) (u : Circle) {ε : ℝ}
    (p : 0 < ε) (h : ∀ x ∈ U, 1/2 ≤ bump u ε (model (shifts l) x)) :
    1/2 * volume.real U / (volume : Measure Torus).real univ ≤
      WindowLaw.joint l (bump u ε) := by
  let f := fun x => bump u ε (tuple l x)
  have eq : WindowLaw.joint l (bump u ε) = ErgodicMean.mean volume f := by
    unfold WindowLaw.joint f
    simp only [tuple,Angles.phase,Rotation.step]
  have m : Measurable (tuple l) :=
    e.continuous.measurable.prodMk (measurable_pi_lambda _ fun _ =>
      Angles.phase_meas.comp (measurable_id.add measurable_const))
  have int : Integrable f volume :=
    Integrable.of_bound ((VanishingWindows.continuous u ε).measurable.comp m).aestronglyMeasurable 1
      (ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (nonneg u ε (tuple l x))]
        exact bounded _ p _)
  rw [eq,ErgodicMean.mean]
  apply div_le_div_of_nonneg_right _ measureReal_nonneg
  have q : 1/2 * volume.real U ≤ ∫ x in U, f x :=
    setIntegral_ge_of_const_le_real a.measurableSet (measure_ne_top _ _) h int.integrableOn
  exact q.trans (setIntegral_le_integral int (ae_of_all _ fun _ => nonneg _ _ _))

def works (u : Circle) (ε : ℝ) (S : Set (Fin d → Torus)) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ l : Fin d → ℕ, shifts l ∈ S → c ≤ WindowLaw.joint l (bump u ε)

theorem everywhere (d : ℕ) (u : Circle) {ε : ℝ} (p : 0 < ε) :
    works (d := d) u ε univ := by
  refine (isCompact_univ : IsCompact (univ : Set (Fin d → Torus))).induction_on
    (p := works u ε) ?_ ?_ ?_ ?_
  · exact ⟨1,one_pos,fun _ h => False.elim h⟩
  · rintro _ _ a ⟨c,q,h⟩
    exact ⟨c,q,fun l b => h l (a b)⟩
  · rintro _ _ ⟨c,q,h⟩ ⟨b,v,t⟩
    refine ⟨min c b,lt_min q v,fun l a => ?_⟩
    exact a.elim (fun m => (min_le_left _ _).trans (h l m))
      (fun m => (min_le_right _ _).trans (t l m))
  · intro t _
    obtain ⟨S,b,U,a,o,h⟩ := box t u p
    have pos : 0 < volume.real U :=
      ENNReal.toReal_pos (a.measure_ne_zero volume o) (measure_ne_top _ _)
    refine ⟨S,mem_nhdsWithin_of_mem_nhds b,1/2 * volume.real U /
      (volume : Measure Torus).real univ,div_pos (mul_pos (by norm_num) pos) measureReal_univ_pos,?_⟩
    intro l m
    exact lower a l u p (h _ m)

theorem all (d : ℕ) (u : Circle) {ε : ℝ} (p : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ l : Fin d → ℕ, c ≤ WindowLaw.joint l (bump u ε) := by
  obtain ⟨c,q,h⟩ := everywhere d u p
  exact ⟨c,q,fun l => h l (mem_univ _)⟩

end SliceOscillations.Visits.PositiveFloor
