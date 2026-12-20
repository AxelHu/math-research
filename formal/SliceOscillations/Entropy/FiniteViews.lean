import SliceOscillations.Weyl
import Mathlib.Dynamics.TopologicalEntropy.CoverEntropy

/-! Finite angular frames generate the uniformity of the entire record
space. The same comparison works on every compact invariant subset. -/

noncomputable section
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
namespace SliceOscillations.Entropy.FiniteViews

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Paths Tracks Uniformity Orbit.Truncation

theorem converge {p q : ℕ → Space}
    (h : ∀ n, dist (Tracks.take n (p n)) (Tracks.take n (q n)) < radius n) :
    Tendsto (fun n => (p n,q n)) atTop (𝓤 Space) := by
  rw [uniformity_prod,tendsto_inf,tendsto_comap_iff,tendsto_comap_iff,Pi.uniformity,
    tendsto_iInf]
  constructor
  · apply tendsto_uniformity_iff_dist_tendsto_zero.mpr
    refine squeeze_zero (fun _ => dist_nonneg) ?_ Orbit.Truncation.limit
    intro n
    exact (le_max_left _ _).trans (show
      max (dist (p n).1 (q n).1) (dist (Tracks.take n (p n)).2 (Tracks.take n (q n)).2)
        ≤ radius n from (h n).le)
  intro j
  rw [tendsto_comap_iff,tendsto_uniformity_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ Orbit.Truncation.limit
  filter_upwards [eventually_gt_atTop j] with n a
  have u := dist_le_pi_dist (Tracks.take n (p n)).2 (Tracks.take n (q n)).2 ⟨j,a⟩
  exact u.trans ((le_max_right _ _).trans (show
    max (dist (p n).1 (q n).1) (dist (Tracks.take n (p n)).2 (Tracks.take n (q n)).2)
      ≤ radius n from (h n).le))

theorem frame {U : SetRel Space Space} (m : U ∈ 𝓤 Space) :
    ∃ d : ℕ, ∃ δ > 0, ∀ x y,
      dist (Tracks.take d x) (Tracks.take d y) < 3*δ → (x,y) ∈ U := by
  by_contra! b
  have each (n : ℕ) : ∃ x y, dist (Tracks.take n x) (Tracks.take n y) < radius n ∧
      (x,y) ∉ U := by
    obtain ⟨x,y,h,g⟩ := b n (radius n / 3) (by unfold radius; positivity)
    exact ⟨x,y,by linarith,g⟩
  choose p q h v using each
  obtain ⟨n,a⟩ := ((converge h).eventually (show ∀ᶠ z in 𝓤 Space, z ∈ U from m)).exists
  exact v n a

theorem move_iterate (p : Space) (i : ℕ) : (move 1)^[i] p = move i p := by
  induction i with
  | zero =>
    simp only [Function.iterate_zero_apply,move,turn,zero_smul,add_zero,zero_add,Prod.mk.eta]
  | succ i ih =>
    rw [Function.iterate_succ_apply',ih,move_add]

end SliceOscillations.Entropy.FiniteViews
