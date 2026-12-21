import CutOverlaps.AngularLaw

/-! Rate comparison from the angular entropy input. In particular
the derivative labels and the original report are not assumed to
provide a geometric test, a compatible list, or local scale bounds. -/

noncomputable section
open Set Filter Topology MobiusOverlaps.Cuts
namespace CutOverlaps.Components.Realized
open Geometric Angles

variable {A 𝕜 D : Type*} [RCLike 𝕜] [MeasurableSpace A]
    {g : A → 𝕜 → 𝕜} {I Z T : Set 𝕜} {d₁ : ℝ}

attribute [local instance] outer_compact

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] [Fintype D]

theorem angular (r : Realized g I D) (f : Angles.Readout 𝕜 D)
    (standard : Distortion.Standard f r.observation) (p : Process A) (hp : p.Positive)
    (compact : IsCompact Z) (live : Z.Nonempty) (carrier : IsCompact T)
    (conn : IsPreconnected T) (sub : Z ⊆ T) (inside : T ⊆ r.core)
    (forward : ∀ a, MapsTo (g a) Z Z)
    (smooth : ∀ a, AnalyticOnNhd 𝕜 (g a) Z)
    (small : ∀ a, ∀ x ∈ Z, ‖deriv (g a) x‖ < 1)
    (moves : ¬ ∃ x ∈ Z, ∀ a, g a x = x)
    (zero : ∀ a : ℕ, 0 < a → ∃ q : ℕ, 0 < q ∧ OffDiscs r.system (a+3) q)
    (nn : 0 ≤ d₁) (thin : d₁ < Fintype.card D)
    (prof : UniformProfile p r.observation.coding d₁)
    (sampling : AngularInput p r.observation f) :
    ∃ R θ : ℝ,
      Tendsto (fun n : ℕ => entropyOf p (originalLabel g I n) / (n:ℝ)) atTop (𝓝 R) ∧
      r.observation.coding.Good p.law θ ∧
      ∀ S : ℝ, OrdinaryReports r.system.inner p S →
        ExpReports r.system.inner p S ∧
          ∀ (B c₀ : ℝ) (ℓ : ℕ), 1 ≤ B → 0 < c₀ → 0 < ℓ →
            SectionLaw r.system.extension B c₀ ℓ → R ≤ S := by
  obtain ⟨x,hx⟩ := live
  have incl := sub.trans inside
  obtain ⟨R,θ,limit,good,H,D₀,L,_,e,W,_,B₀,main⟩ :=
    r.dyadic f standard ℕ p hp compact ⟨x,incl hx⟩ hx incl forward smooth small moves
      zero nn thin prof
  obtain ⟨d⟩ := Distortion.analytic r.system compact (incl.trans r.system.sub) forward smooth small
  refine ⟨R,θ,limit,good,?_⟩
  intro S reports
  exact main S reports fun _ ha =>
    sampling.law d hx moves carrier conn sub inside ha e B₀

end CutOverlaps.Components.Realized
