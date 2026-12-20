import SliceOscillations.Paths.Tracks

/-! The angular graph belongs to the observed hull almost everywhere.
A cutoff of the distance from each finite tail detects membership using
only the fixed-window theorem. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Paths.GraphLaw

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Tracks Distribution Averages.Maximal

variable {x : Torus} {a : ℕ → ℝ} {d : ℕ}

theorem read (law : WindowLaw.Law (e x) a) {φ : Frame d → ℝ}
    (c : Continuous φ) :
    Tendsto (avg (fun n => φ (take d (trace x a n)))) atTop
      (𝓝 (ErgodicMean.mean volume (fun z => φ (take d (Tracks.graph z))))) := by
  let f := fun w : Circle × (Fin d → ℝ) => φ (e.symm w.1,w.2)
  have u : Continuous f :=
    c.comp ((e.symm.continuous.comp continuous_fst).prodMk continuous_snd)
  have l := law d Fin.val f u
  simp only [f,Windows.read,WindowLaw.directions,WindowLaw.joint,← Rotation.step,
    e.symm_apply_apply] at l
  exact l

def test (U : Set (Frame d)) (w : Frame d) := min 1 (infDist w U)

theorem tail (law : WindowLaw.Law (e x) a) (d L : ℕ) :
    ∀ᵐ z : Torus, take d (Tracks.graph z) ∈ closure (views x a d L) := by
  let U := views x a d L
  let f (z : Torus) := test U (take d (Tracks.graph z))
  let g (n : ℕ) := test U (take d (trace x a n))
  have c : Continuous (test U) := continuous_const.min (continuous_infDist_pt U)
  have b : 0 ≤ f := fun _ => le_min zero_le_one infDist_nonneg
  have i : Integrable f volume := by
    have m : Measurable f := c.measurable.comp
      ((continuous_take d).measurable.comp measurable_graph)
    refine (integrable_const (1:ℝ)).mono' m.aestronglyMeasurable ?_
    filter_upwards with z
    rw [Real.norm_of_nonneg (b z)]
    exact min_le_left _ _
  have eventual (n : ℕ) : g (n+L) = 0 := by
    have m : take d (trace x a (n+L)) ∈ U := ⟨n+L,Nat.le_add_left _ _,rfl⟩
    unfold g
    rw [test,infDist_zero_of_mem m,min_eq_right zero_le_one]
  have t : Tendsto (avg g) atTop (𝓝 0) := by
    refine (Shift.iff g L 0).mp ?_
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
    simp only [avg,eventual,Finset.sum_const_zero,mul_zero]
  have z : ErgodicMean.mean volume f = 0 := tendsto_nhds_unique (read law c) t
  have w : (∫ u, f u) = 0 := (div_eq_zero_iff.mp z).resolve_right
    (ne_of_gt measureReal_univ_pos)
  have eqa := (integral_eq_zero_iff_of_nonneg b i).mp w
  have ne : U.Nonempty := ⟨_,⟨L,Nat.le_refl L,rfl⟩⟩
  filter_upwards [eqa] with u r
  change min 1 (infDist (take d (Tracks.graph u)) U) = (0:ℝ) at r
  refine (mem_closure_iff_infDist_zero ne).mpr ?_
  apply le_antisymm _ infDist_nonneg
  by_contra! h
  exact (lt_min zero_lt_one h).ne r.symm

theorem all (law : WindowLaw.Law (e x) a) :
    ∀ᵐ z : Torus, Tracks.graph z ∈ hull x a :=
  ae_all_iff.mpr fun d => ae_all_iff.mpr fun L => tail law d L

end SliceOscillations.Paths.GraphLaw
