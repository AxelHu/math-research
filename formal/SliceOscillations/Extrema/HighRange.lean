import SliceOscillations.Extrema.HighWindows

/-! For joint exceedances with at least one positive threshold the
limiting interval starts at zero. Only marginal non-atomicity is required. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Extrema.HighRange

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Distribution Orbit Orbit.ContinuousWindows TestBounds Visits.LocalControl
open AngularEvents Intersections

variable {d : ℕ} {t : Fin d → ℝ} {v : Circle} {y : ℝ} {a : ℕ → ℝ}

theorem zero (law : GrowingWindows.Law v a) (p : ∃ j, 0 < t j)
    (l : Fin d → ℕ) (n L : ℕ) : ∃ s ≥ L, sample v a (event t) l s n = 0 := by
  obtain ⟨j,b⟩ := p
  obtain ⟨s,u,_,h⟩ := FrequentRuns.long law (n+l j) L v b
  refine ⟨s,u,?_⟩
  unfold sample Averages.Maximal.avg
  rw [Finset.sum_eq_zero, mul_zero]
  intro i q
  apply Set.indicator_of_notMem
  intro w
  have eq : t j < a (i+s+l j) := w j
  rw [Nat.add_comm i s,Nat.add_assoc] at eq
  exact eq.not_ge ((le_abs_self _).trans (h _ (Nat.add_lt_add_right (Finset.mem_range.mp q) _)).le)

theorem fill (law : WindowLaw.Law v a) (g : GrowingWindows.Law v a)
    (h : ∀ j, Ramp.regular (t j)) (p : ∃ j, 0 < t j) {ε : ℝ} (q : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (l : Fin d → ℕ) (L : ℕ), ∀ z ∈ Icc 0 (mass l t),
      ∃ s ≥ L, |sample v a (event t) l s n-z| < ε := by
  filter_upwards [BlockMath.small 1 1 q,eventually_gt_atTop 0] with n e f l L z b
  have u (i : ℕ) : |trace v a (event t) l i| ≤ 1 := by
    unfold trace
    rw [abs_of_nonneg (event_bound _ _).1]
    exact (event_bound _ _).2
  refine Crossing.interval u (HighWindows.origin_limit law h l) q b.1 b.2 f e
    (fun K => ?_) L
  obtain ⟨s,m,o⟩ := zero g p l n K
  exact ⟨s,m,lt_of_eq_of_lt o (by linarith)⟩

def Limit (v : Circle) (a : ℕ → ℝ) (t : Fin d → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ l : Fin d → ℕ,
    (∀ s, sample v a (event t) l s n < mass l t + ε) ∧
    (∀ L : ℕ, ∃ s ≥ L, sample v a (event t) l s n = 0) ∧
    (∀ L : ℕ, ∀ z ∈ Icc 0 (mass l t), ∃ s ≥ L, |sample v a (event t) l s n-z| < ε)

theorem all (adm : Admissible v y) (law : Orbit.Main.Record v (CountLaw.sample v y))
    (h : ∀ j, Ramp.regular (t j)) (p : ∃ j, 0 < t j) :
    Limit v (CountLaw.sample v y) t := by
  intro ε q
  filter_upwards [HighWindows.upper adm law.fixed h q,fill law.fixed law.growing h p q]
    with n a' b l
  exact ⟨a' l,zero law.growing p l n,b l⟩

end SliceOscillations.Extrema.HighRange
