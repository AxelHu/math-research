import SliceOscillations.Paths.Order

/-! Every limiting record has a predecessor of any prescribed depth.
The projected count trajectory is bounded, so a single convergent subsequence
of earlier starting records supplies that predecessor. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Paths.Backward

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Tracks Distribution Visits.LocalControl

variable {x : Torus} {a : ℕ → ℝ} {p : Space}

theorem onto {M : ℝ} (b : ∀ n, a n ∈ Icc 0 M) (k : ℕ) :
    move k '' hull x a = hull x a := by
  refine Subset.antisymm (image_subset_iff.mpr fun _ m => Limits.forward m k) ?_
  intro p m
  obtain ⟨s,t,c⟩ := Limits.extract m
  let r := fun j => s j - k
  have u : Tendsto r atTop atTop := (tendsto_sub_atTop_nat k).comp t
  have prod : IsCompact {a : ℕ → ℝ | ∀ i, a i ∈ Icc (0:ℝ) M} :=
    isCompact_pi_infinite (s := fun _ : ℕ => Icc (0:ℝ) M) fun _ => isCompact_Icc
  have cp := (isCompact_univ (X := Torus)).prod prod
  obtain ⟨q,_,g,e,d⟩ := cp.tendsto_subseq (x := fun j => trace x a (r j))
    (fun _ => ⟨mem_univ _,fun _ => b _⟩)
  refine ⟨q,Limits.enters (u.comp e.tendsto_atTop) d,?_⟩
  apply tendsto_nhds_unique (((continuous_move k).tendsto q).comp d)
  refine (c.comp e.tendsto_atTop).congr' ?_
  filter_upwards [(t.comp e.tendsto_atTop).eventually (eventually_ge_atTop k)] with j w
  change trace x a (s (g j)) = move k (trace x a (r (g j)))
  change k ≤ s (g j) at w
  unfold trace r
  rw [move_add,Nat.sub_add_cancel w]

theorem actual {y : ℝ} (h : Admissible (e x) y) (k : ℕ) :
    move k '' Order.actual x y = Order.actual x y := by
  obtain ⟨_,b,_⟩ := CountLaw.bounded h.1 h.2
  exact onto b k

end SliceOscillations.Paths.Backward
