import CutOverlaps.GridCap

/-! A formula for the entropy dimension of the actual coded
measure. The four additional analytic inputs are only needed
strictly below the ambient dimension. -/

noncomputable section
open Set Filter Topology MobiusOverlaps.Cuts
namespace CutOverlaps.Components.Realized
open Geometric Angles

variable {A 𝕜 D : Type*} [RCLike 𝕜] [MeasurableSpace A]
    {g : A → 𝕜 → 𝕜} {I Z T : Set 𝕜}

attribute [local instance] outer_compact

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] [Fintype D]

theorem capped (r : Realized g I D) (f : Angles.Readout 𝕜 D)
    (standard : Distortion.Standard f r.observation) (p : Process A) (hp : p.Positive)
    (compact : IsCompact Z) (live : Z.Nonempty) (carrier : IsCompact T)
    (conn : IsPreconnected T) (sub : Z ⊆ T) (inside : T ⊆ r.core)
    (forward : ∀ a, MapsTo (g a) Z Z)
    (smooth : ∀ a, AnalyticOnNhd 𝕜 (g a) Z)
    (small : ∀ a, ∀ x ∈ Z, ‖deriv (g a) x‖ < 1)
    (moves : ¬ ∃ x ∈ Z, ∀ a, g a x = x)
    (inputs : r.observation.ratio p < Fintype.card D →
      (∀ a : ℕ, 0 < a → ∃ q : ℕ, 0 < q ∧ OffDiscs r.system (a+3) q) ∧
      AngularInput p r.observation f ∧
      OrdinaryReports r.system.inner p (r.observation.projectionEntropy p) ∧
      ∃ B c₀ : ℝ, ∃ ℓ : ℕ, 1 ≤ B ∧ 0 < c₀ ∧ 0 < ℓ ∧
        SectionLaw r.system.extension B c₀ ℓ) :
    0 < r.observation.lyapunov p ∧
    0 ≤ r.observation.projectionEntropy p ∧
    r.observation.projectionEntropy p ≤ rateOf r.system.inner p ∧
    Tendsto (fun n : ℕ => entropyOf p (originalLabel g I n) / (n:ℝ)) atTop
      (𝓝 (rateOf r.system.inner p)) ∧
    r.observation.ratio p = min (Fintype.card D:ℝ)
      (rateOf r.system.inner p / r.observation.lyapunov p) ∧
    UniformProfile p r.observation.coding
      (min (Fintype.card D:ℝ) (rateOf r.system.inner p / r.observation.lyapunov p)) ∧
    Tendsto (fun L : ℕ => entropyOf p (r.observation.coding.cell 0 L) / L) atTop
      (𝓝 (min (Fintype.card D:ℝ) (rateOf r.system.inner p / r.observation.lyapunov p))) := by
  have incl := sub.trans inside
  obtain ⟨d⟩ := Distortion.analytic r.system compact (incl.trans r.system.sub) forward smooth small
  have pos := r.observation.lyapunov_positive d live incl p
  obtain ⟨nn,lower⟩ := r.observation.projection_bounds p
  have limit := r.observation.grid_limit d live incl p
  have prof := r.observation.entropy_profile d live incl p
  have cap := r.observation.ratio_cap d live incl p
  have le : r.observation.ratio p ≤ rateOf r.system.inner p / r.observation.lyapunov p :=
    div_le_div_of_nonneg_right lower pos.le
  have eq : r.observation.ratio p = min (Fintype.card D:ℝ)
      (rateOf r.system.inner p / r.observation.lyapunov p) := by
    apply le_antisymm (le_min cap le)
    rcases cap.eq_or_lt with full | thin
    · exact (min_le_left _ _).trans_eq full.symm
    obtain ⟨zero,sampling,report,B,c₀,ℓ,big,positive,len,sections⟩ := inputs thin
    have exactRate := (r.equality f standard p hp compact live carrier conn sub inside
      forward smooth small moves zero thin sampling report big positive len sections).1
    exact (min_le_right _ _).trans_eq (congrArg (· / r.observation.lyapunov p) exactRate)
  rw [eq] at limit prof
  exact ⟨pos,nn,lower,r.rate p,eq,prof,limit⟩

end CutOverlaps.Components.Realized
