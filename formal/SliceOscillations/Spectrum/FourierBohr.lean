import SliceOscillations.Spectrum.Modulated

/-! A single observation determines every Fourier–Bohr coefficient.
The quantified universal limit follows from the window law at that observation. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Spectrum.FourierBohr

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Distribution Modulated Atoms Residual

def observed (a : ℕ → ℝ) := Geometric.read (fun n => (a n : ℂ))

theorem limit {x z : Torus} {a : ℕ → ℝ} {c : ℂ}
    (law : WindowLaw.Law (e x) a) (event : ∀ᶠ s in atTop, value x z s = c) :
    Tendsto (observed a z) atTop (𝓝 c) := by
  refine Metric.tendsto_nhds.mpr fun ε p => ?_
  have p' : 0 < ε / 2 := half_pos p
  obtain ⟨s,u,h⟩ := (event.and (Polynomials.small.eventually
    (gt_mem_nhds (sq_pos_of_pos p')))).exists
  have close := (Polynomials.empirical law s).eventually (gt_mem_nhds h)
  have t := polynomial x z s
  rw [u] at t
  filter_upwards [close,Metric.tendsto_nhds.mp t (ε/2) p'] with n r b
  have q : ‖observed a z n - Geometric.read (sampled x s) z n‖ ^ 2 < (ε/2)^2 :=
    lt_of_le_of_lt (bound _ _ _ _) r
  have w : dist (observed a z n) (Geometric.read (sampled x s) z n) < ε/2 := by
    rw [dist_eq_norm]
    nlinarith
  exact lt_of_le_of_lt (dist_triangle _ _ _) ((add_lt_add w b).trans_eq (add_halves ε))

structure Record (v : Circle) (a : ℕ → ℝ) : Prop where
  resonant : ∀ i : ℤ,
    Tendsto (observed a (freq i)) atTop (𝓝 (fourier i (e.symm v) * fourierCoeff width i))
  other : ∀ z : Torus, z ∉ range freq → Tendsto (observed a z) atTop (𝓝 0)

theorem from_joint {v : Circle} {a : ℕ → ℝ} (law : WindowLaw.Law v a) : Record v a := by
  have h : WindowLaw.Law (e (e.symm v)) a := by rwa [e.apply_symm_apply]
  exact ⟨fun _ => limit h (Modulated.resonant _ _),fun _ ne => limit h (Modulated.other _ _ ne)⟩

theorem all : ∀ᵐ θ : ℝ, ∀ᵐ y ∂volume.restrict (N (Circle.exp θ)),
    Record (Circle.exp θ) (CountLaw.sample (Circle.exp θ) y) := by
  filter_upwards [Main.all] with θ h
  exact h.mono fun _ r => from_joint r.joint

end SliceOscillations.Spectrum.FourierBohr
