import SliceOscillations.Weyl.Filters
import SliceOscillations.Weyl.FrameReturns

/-! The admissible scale set may be unknown. Radial observables and the
comparison of fixed and moving delays have explicit upper and lower answers. -/

noncomputable section
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
namespace SliceOscillations.Weyl.Main

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Paths Tracks Optimal Distribution

variable {x : Torus} {y : ℝ}

theorem extrema (h : Paths.Main.Good x y) {F : Space → ℝ} (f : Continuous F) :
    ∃ a ∈ scales x y, ∃ b ∈ scales x y,
      (∀ c ∈ scales x y, Profile.value F c ∈ Icc (Profile.value F a) (Profile.value F b)) ∧
      Exact.Range (start x y) F (Profile.value F a) (Profile.value F b) ∧
      ∀ L : ℕ → ℕ,
        Tendsto (fun n => sInf (Envelope.targets (Weyl.Windows.sequence (start x y) F) (L n) n))
          atTop (𝓝 (Profile.value F a)) ∧
        Tendsto (fun n => sSup (Envelope.targets (Weyl.Windows.sequence (start x y) F) (L n) n))
          atTop (𝓝 (Profile.value F b)) := by
  obtain ⟨a,m,b,r,u,w⟩ := Optimal.full h f
  exact ⟨a,m,b,r,u,w,fun L => ⟨Envelope.lower w L,Envelope.upper w L⟩⟩

theorem separation (h : Paths.Main.Good x y) (L K : ℕ → ℕ)
    {d : ℕ → ℝ} (p : ∀ n, 0 < d n) (t : Tendsto d atTop (𝓝 0)) :
    (∀ k, Tendsto
      (fun n => sSup ((fun s => Differences.gap (CountLaw.sample (e x) y) k s n) '' Ici (L n)))
      atTop (𝓝 (Differences.cost k))) ∧
    Tendsto (fun n => sSup (Nonuniform.costs (K n) (d n))) atTop (𝓝 0) ∧
    0 < MaxPair.moment ∧
    Tendsto (fun n => sSup (Nonuniform.windows (CountLaw.sample (e x) y) n (L n) (K n) (d n)))
      atTop (𝓝 MaxPair.moment) :=
  ⟨fun k => Differences.upper h k L,Nonuniform.fixed K p t,Moments.positive,
    Nonuniform.optimized h L K p t⟩

theorem typical : ∀ᵐ θ : ℝ, ∀ᵐ y ∂volume.restrict (N (Circle.exp θ)),
    let x := (θ : Torus)
    (∀ F : Space → ℝ, Continuous F → Radial.Between F →
      Exact.Range (start x y) F (Radial.floorValue F) (Radial.angular F)) ∧
    (∀ k, Exact.Range (start x y) (Differences.test k) 0 (Differences.cost k)) ∧
    ∀ d : ℕ, ∀ ε > 0, ∃ k : ℕ, 0 < k ∧ ∀ᶠ n in atTop, ∀ p ∈ Weyl.Windows.orbit (start x y),
      (∑ i ∈ Finset.range n, Frames.distAt d k p i) ≤ n * ε := by
  filter_upwards [Paths.Main.typical] with θ a
  filter_upwards [a] with y u
  exact ⟨fun _ => Radial.all u,Differences.exact u,fun d _ => FrameReturns.all u d⟩

end SliceOscillations.Weyl.Main
