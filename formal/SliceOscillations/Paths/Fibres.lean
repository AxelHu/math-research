import SliceOscillations.Paths.Dark
import SliceOscillations.Paths.Order

/-! One sequence of times collapses an entire fibre to any prescribed
point on the zero section. Proximality is exactly equality of the angular
coordinate. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Paths.Fibres

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Tracks Distribution Visits.LocalControl

variable {x z : Torus} {y : ℝ} {p q : Space}

theorem singleton (h : Order.Under p) (d : Dark.flat p.1) :
    p = Tracks.zero p.1 := by
  refine Prod.ext rfl ?_
  exact funext fun i => le_antisymm ((h i).2.trans_eq (d i)) (h i).1

theorem together (z u : Torus) :
    ∃ s : ℕ → ℕ, Tendsto s atTop atTop ∧
      ∀ p : Space, Order.Under p → p.1 = z →
        Tendsto (fun j => move (s j) p) atTop (𝓝 (Tracks.zero u)) := by
  obtain ⟨s,b,t,f⟩ := Dark.collapse z u
  refine ⟨s,b,fun p h e => ?_⟩
  subst z
  refine t.prodMk_nhds (tendsto_pi_nhds.mpr fun i => ?_)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (f i)
    (fun j => (h (s j+i)).1) (fun j => (h (s j+i)).2)

def Proximal (p q : Space) : Prop :=
  ∃ (r : Space) (s : ℕ → ℕ), Tendsto s atTop atTop ∧
    Tendsto (fun j => move (s j) p) atTop (𝓝 r) ∧
    Tendsto (fun j => move (s j) q) atTop (𝓝 r)

theorem same (h : Proximal p q) : p.1 = q.1 := by
  obtain ⟨r,s,_,a,b⟩ := h
  have l := ((continuous_fst.tendsto r).comp a).dist ((continuous_fst.tendsto r).comp b)
  have eq : Tendsto (fun _ : ℕ => dist p.1 q.1) atTop (𝓝 0) := by
    simpa only [comp_def,move,turn,dist_add_right,dist_self] using l
  exact dist_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds eq)

theorem iff (hp : Order.Under p) (hq : Order.Under q) : Proximal p q ↔ p.1 = q.1 := by
  refine ⟨same,fun e => ?_⟩
  obtain ⟨s,b,t⟩ := together p.1 0
  exact ⟨_,s,b,t p hp rfl,t q hq e.symm⟩

theorem flat_fibres (h : Admissible (e x) y) :
    ∀ᶠ z in residual Torus, ∀ p ∈ Order.actual x y, p.1 = z → p = Tracks.zero z := by
  filter_upwards [Dark.residual_flat] with z u p m a
  subst z
  exact singleton (Order.under h m) u

end SliceOscillations.Paths.Fibres
