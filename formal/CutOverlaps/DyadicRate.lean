import CutOverlaps.DyadicSampling
import CutOverlaps.TaylorRate

/-! Analytic one-letter hypotheses supply the scale and
all distortion estimates of the derivative observation. -/

noncomputable section
open Set Filter Topology MobiusOverlaps.Cuts
namespace CutOverlaps.Components.Realized
open Geometric Angles

variable {A 𝕜 D : Type*} [RCLike 𝕜] [MeasurableSpace A]
    {g : A → 𝕜 → 𝕜} {I Z : Set 𝕜} {d₁ : ℝ}

attribute [local instance] outer_compact

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] [Fintype D]

theorem dyadic (r : Realized g I D) (f : Angles.Readout 𝕜 D)
    (standard : Distortion.Standard f r.observation) (ι : Type*) (p : Process A) (hp : p.Positive)
    (compact : IsCompact Z) (x : r.core) (hx : (x:𝕜) ∈ Z) (sub : Z ⊆ r.core)
    (forward : ∀ a, MapsTo (g a) Z Z)
    (smooth : ∀ a, AnalyticOnNhd 𝕜 (g a) Z)
    (small : ∀ a, ∀ x ∈ Z, ‖deriv (g a) x‖ < 1)
    (moves : ¬ ∃ x ∈ Z, ∀ a, g a x = x)
    (zero : ∀ a : ℕ, 0 < a → ∃ q : ℕ, 0 < q ∧ OffDiscs r.system (a+3) q)
    (nn : 0 ≤ d₁) (thin : d₁ < Fintype.card D) (prof : UniformProfile p r.observation.coding d₁) :
    ∃ R θ : ℝ,
      Tendsto (fun n : ℕ => entropyOf p (originalLabel g I n) / (n:ℝ)) atTop (𝓝 R) ∧
      r.observation.coding.Good p.law θ ∧
      ∃ H D₀ : ℕ → ℕ, ∃ L : ℕ → ℝ, (∀ a, 0 < H a ∧ 0 ≤ L a) ∧
        ∃ e : Exponents d₁ (Fintype.card D), ∃ W : ℕ, 0 < W ∧ ∃ B₀ : ℕ → ℕ,
          ∀ S : ℝ, OrdinaryReports r.system.inner p S →
            (∀ a : ℕ, 0 < a → Nonempty
              (DyadicLaw ι p r.observation f x θ a (H a) (D₀ a) (L a) e W B₀)) →
            ExpReports r.system.inner p S ∧
              ∀ (B c₀ : ℝ) (ℓ : ℕ), 1 ≤ B → 0 < c₀ → 0 < ℓ →
                SectionLaw r.system.extension B c₀ ℓ → R ≤ S := by
  obtain ⟨R,θ,limit,good,H,D₀,L,bounds,e,W,hW,main⟩ :=
    r.taylor f ι p hp compact ⟨x,hx⟩ sub forward small moves zero nn thin prof
  obtain ⟨data⟩ := Distortion.analytic r.system compact (sub.trans r.system.sub) forward smooth small
  choose B₀ uniform using data.bands r.observation sub hx standard
  refine ⟨R,θ,limit,good,H,D₀,L,bounds,e,W,hW,B₀,?_⟩
  intro S reports samples
  refine main S reports fun a ha => ?_
  obtain ⟨t⟩ := samples a ha
  exact ⟨t.taylor uniform⟩

end CutOverlaps.Components.Realized
