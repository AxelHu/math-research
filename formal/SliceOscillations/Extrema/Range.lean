import SliceOscillations.Extrema.Lower
import SliceOscillations.Extrema.Crossing
import SliceOscillations.Extrema.Upper

/-! The set of moving block means fills exactly the interval between
the zero and angular tests in the limit. The estimate is uniform in
all lag tuples and permits arbitrary lower bounds on observation starts. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Extrema.Range

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Distribution Orbit ContinuousWindows TestBounds Visits.LocalControl

variable {d : ℕ} {v : Circle} {y : ℝ} {a : ℕ → ℝ} {M : ℝ} {φ : Test d}

theorem ordered (h : ∀ i, 0 ≤ a i) (law : WindowLaw.Law v a)
    (c : Continuous φ) (m : Increasing φ) (l : Fin d → ℕ) :
    Lower.flat φ ≤ WindowLaw.joint l φ := by
  have t : Tendsto (fun n => sample v 0 φ l 0 n) atTop (𝓝 (Lower.flat φ)) := by
    refine Metric.tendsto_nhds.mpr fun ε p => ?_
    filter_upwards [Lower.zero v c p] with n f
    rw [Real.dist_eq]
    exact f l 0
  exact le_of_tendsto_of_tendsto' t (origin law c l) (fun n =>
    TestBounds.compare (a := (0:ℕ → ℝ)) (b := a) (fun _ => le_rfl) v m l 0 n (fun i _ => h i))

theorem fill (h : ∀ i, a i ∈ Icc 0 M) (law : WindowLaw.Law v a)
    (g : GrowingWindows.Law v a) (c : Continuous φ) {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (l : Fin d → ℕ) (L : ℕ),
      ∀ z ∈ Icc (Lower.flat φ) (WindowLaw.joint l φ),
        ∃ s ≥ L, |sample v a φ l s n-z| < ε := by
  obtain ⟨B,b⟩ := TestBounds.bound h v c
  filter_upwards [Lower.attain h g c p,BlockMath.small B 1 p,eventually_gt_atTop 0]
    with n a' t q l L z r
  exact Crossing.interval (b l) (law d l φ c) p r.1 r.2 q t (a' l) L

def Limit (v : Circle) (a : ℕ → ℝ) (φ : Test d) : Prop :=
  (∀ l : Fin d → ℕ, Lower.flat φ ≤ WindowLaw.joint l φ) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ l : Fin d → ℕ,
      (∀ s, sample v a φ l s n ∈ Ioo (Lower.flat φ-ε) (WindowLaw.joint l φ+ε)) ∧
        (∀ L : ℕ, ∀ z ∈ Icc (Lower.flat φ) (WindowLaw.joint l φ),
          ∃ s ≥ L, |sample v a φ l s n-z| < ε)

theorem all (adm : Admissible v y) (h : Orbit.Main.Record v (CountLaw.sample v y))
    (c : Continuous φ) (m : Increasing φ) : Limit v (CountLaw.sample v y) φ := by
  obtain ⟨_,u,_⟩ := CountLaw.bounded adm.1 adm.2
  have b := fun n => (u n).1
  refine ⟨ordered b h.fixed c m,fun ε p => ?_⟩
  filter_upwards [Lower.lower b v c m p,Upper.all adm h.fixed c m p,fill u h.fixed h.growing c p]
    with n f g w l
  exact ⟨fun s => ⟨f l s,g l s⟩,w l⟩

end SliceOscillations.Extrema.Range
