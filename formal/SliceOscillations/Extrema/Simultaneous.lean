import SliceOscillations.Extrema.Rigidity

/-! The same start may be chosen to fit any finite list of tests.
A second start realizes the corresponding zero-vector averages. Both
starts can lie arbitrarily far along the record. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Extrema.Simultaneous

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Distribution Orbit.ContinuousWindows TestBounds Visits.LocalControl

variable {d r : ℕ} {v : Circle} {y : ℝ}

theorem small {δ : Fin r → ℝ} (p : ∀ j, 0 < δ j) :
    ∃ η : ℝ, 0 < η ∧ ∀ j, η < δ j := by
  have g : ∀ᶠ z in 𝓝 (0:ℝ), ∀ j ∈ (Finset.univ : Finset (Fin r)), z < δ j :=
    (eventually_all_finset _).mpr fun j _ => gt_mem_nhds (p j)
  have f : ∀ᶠ z in 𝓝[>] (0:ℝ), 0 < z := self_mem_nhdsWithin
  obtain ⟨η,t,b⟩ := (f.and (g.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨η,t,fun j => b j (Finset.mem_univ j)⟩

theorem all (adm : Admissible v y) (law : Orbit.Main.Record v (CountLaw.sample v y))
    (F : Fin r → Test d) (c : ∀ j, Continuous (F j)) {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (l : Fin d → ℕ) (L : ℕ),
      (∃ s ≥ L, ∀ j, |sample v (CountLaw.sample v y) (F j) l s n - WindowLaw.joint l (F j)| < ε) ∧
      (∃ s ≥ L, ∀ j, |sample v (CountLaw.sample v y) (F j) l s n - Lower.flat (F j)| < ε) := by
  choose δ u b using fun j => Rigidity.near adm law.fixed (c j) p
  obtain ⟨η,t,h⟩ := small u
  have g : ∀ᶠ n in atTop, ∀ j ∈ (Finset.univ : Finset (Fin r)),
      Rigidity.TestAt v (CountLaw.sample v y) (F j) ε (δ j) n :=
    (eventually_all_finset _).mpr fun j _ => b j
  have f := Range.all (d := d) adm law SumTest.continuous SumTest.increasing
  filter_upwards [g,f.2 η t] with n a z l L
  have q := f.1 l
  obtain ⟨s,w,m⟩ := (z l).2 L _ (right_mem_Icc.mpr q)
  obtain ⟨i,k,o⟩ := (z l).2 L _ (left_mem_Icc.mpr q)
  constructor
  · refine ⟨s,w,fun j => (a j (Finset.mem_univ j) l s).1 ?_⟩
    unfold Defect.gap
    rw [abs_sub_comm] at m
    exact (le_abs_self _).trans_lt (m.trans (h j))
  refine ⟨i,k,fun j => (a j (Finset.mem_univ j) l i).2 ?_⟩
  rw [SumTest.flat,sub_zero] at o
  exact (le_abs_self _).trans_lt (o.trans (h j))

end SliceOscillations.Extrema.Simultaneous
