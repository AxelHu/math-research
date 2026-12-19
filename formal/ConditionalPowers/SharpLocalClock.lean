import ConditionalPowers.SharpScalePassage
import ConditionalPowers.OriginalSharpPaper

/-! A single scalar direction for integer examples. A summable loss in
approximate rank-and-cost tests along sparse scales suffices. -/

noncomputable section
namespace ConditionalPowers.SharpLocalClock

open MeasureTheory Set Filter Topology
open scoped ENNReal
open OriginalSharpGP OriginalChartStrictness OriginalGPRotations OriginalGPDarkLaw
  SharpNullSlope SharpScalePassage FibreMeasure

/-- Information about exactly one projection of the fixed 169-map law. -/
def OneDirection (v : Circle) : Prop :=
  volume (N v) = 0 ∧ Lower (sigma v)

/-- Geometry and full mass are automatic for every GP direction. -/
theorem carried (v : Circle) : IsCompact (N v) ∧ (∀ᵐ y ∂sigma v, y ∈ N v) := by
  have cp : IsCompact (N v) :=
    GaussianPins.tiny.compact.image (GaussianPins.continuous_project v)
  refine ⟨cp,?_⟩
  change ∀ᵐ y ∂GaussianPins.tiny.natural.map (GaussianPins.project v), y ∈ N v
  rw [GaussianPins.tiny.projected_law]
  refine (ae_map_iff ((GaussianPins.continuous_project v).comp
    GaussianPins.tiny.code_continuous).measurable.aemeasurable cp.measurableSet).mpr ?_
  exact ae_of_all _ fun x => mem_image_of_mem _ (mem_range_self x)

/-- Differentiation supplies the upper local estimate on that direction. -/
theorem scalar (v : Circle) (h : OneDirection v) : exactLocal (sigma v) 1 := by
  have s : volume ⟂ₘ sigma v :=
    Measure.MutuallySingular.mk h.1 (ae_iff.mp (carried v).2) (by intro x _; exact em (x ∈ N v))
  exact (exact_iff _ s).mpr h.2

/-- The original Section 2 input is sufficient for the new hypothesis. -/
theorem from_clock {ι : Type*} (h : OriginalSharpPaper.ClockData ι) :
    ∃ v : Circle, OneDirection v := by
  obtain ⟨_,_,v,_,_,z⟩ := OriginalSharpGP.concrete
  exact ⟨v,z,(OriginalSharpPaper.line h v).mono fun _ he _ hb =>
    he.eventually_const_lt hb⟩

/-- A test uses one invariant subspace at the chosen point and scale.
There is no simultaneous minimizer or exact dimension label among the data. -/
def Test (v : Circle) (δ z r : ℝ) : Prop :=
  ∃ (V : Submodule ℝ ℂ) (c : ℝ), wStable V ∧ -δ ≤ c ∧
    exponent ≤ Module.finrank ℝ V + c + δ ∧
    (rk (P v) V : ℝ) + c ≤ localSlope (sigma v) z r + δ

theorem bound {v : Circle} {δ z r : ℝ} (h : Test v δ z r) :
    1 - 2*δ ≤ localSlope (sigma v) z r := by
  obtain ⟨V,c,stable,hc,src,line⟩ := h
  rcases OriginalGPRotations.trivial V stable with bot | top
  · rw [bot,finrank_bot,Nat.cast_zero,zero_add] at src
    linarith [OriginalGPDarkLaw.big,Nat.cast_nonneg (α:=ℝ) (rk (P v) V)]
  · rw [top,topRank,Nat.cast_one] at line
    linarith

/-- For every accuracy choose a different sequence of scales whose
successive logarithms have ratio tending to one. It suffices that the
outer probability of test failure is summable along this sequence. -/
theorem from_budgets (v : Circle) (nul : volume (N v) = 0)
    (δ : ℕ → ℝ) (lim : Tendsto δ atTop (𝓝 0))
    (budget : ∀ j, ∃ r : ℕ → ℝ, Scales r ∧
      (∑' n, sigma v {z | ¬ Test v (δ j) z (r n)}) ≠ ∞) :
    OneDirection v := by
  refine ⟨nul,of_budgets (sigma v) (fun j => 2 * δ j) ?_ ?_⟩
  · simpa using lim.const_mul 2
  intro j
  obtain ⟨r,hr,hf⟩ := budget j
  refine ⟨r,hr,ne_top_of_le_ne_top hf (ENNReal.tsum_le_tsum fun n => measure_mono ?_)⟩
  intro z hz test
  exact (not_lt.mpr (bound test)) hz

end ConditionalPowers.SharpLocalClock
