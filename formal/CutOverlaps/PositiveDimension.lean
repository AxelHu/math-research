import CutOverlaps.OriginalCriterion

/-! The formula with projection entropy, including strict
positivity, has no sampling, ordinary report or section input. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
namespace CutOverlaps.Components.Realized
open Phase.Presentation

variable {A 𝕜 D : Type*} [RCLike 𝕜] [MeasurableSpace A]
    [MeasurableSingletonClass A] [Fintype A] [Nonempty A] [Fintype D]
    [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    {g : A → 𝕜 → 𝕜} {I : Set 𝕜} (r : Realized g I D) (p : Process A)

def Intrinsic : Prop :=
    0 < r.observation.lyapunov p ∧
    0 ≤ r.observation.projectionEntropy p ∧
    r.observation.projectionEntropy p ≤ rateOf r.system.inner p ∧
    Tendsto (fun n : ℕ => entropyOf p (originalLabel g I n) / (n:ℝ)) atTop
      (𝓝 (rateOf r.system.inner p)) ∧
    Ball.Hausdorff (r.observation.imageLaw p) (r.observation.ratio p) ∧
    (0 < r.observation.ratio p ↔ ¬ ∃ x ∈ I, ∀ i, g i x = x) ∧
    (NoAtoms (r.observation.imageLaw p) ↔ 0 < r.observation.ratio p)

theorem intrinsic (hp : p.Positive) (compact : IsCompact I) (live : I.Nonempty)
    (inv : ∀ i, MapsTo (g i) I I) (smooth : ∀ i, AnalyticOnNhd 𝕜 (g i) I)
    (bound : ∀ i, ∀ x ∈ I, ‖deriv (g i) x‖ < 1) : r.Intrinsic p := by
  obtain ⟨d⟩ := Distortion.analytic r.system compact (r.contains.trans r.system.sub)
    inv smooth bound
  have χ := r.observation.lyapunov_positive d live r.contains p
  have iffpos : 0 < r.observation.ratio p ↔ ¬ ∃ x ∈ I, ∀ i, g i x = x := by
    rw [ratio,lt_div_iff₀ χ,zero_mul,r.entropy_iff p hp]
  have rates := r.observation.projection_bounds p
  exact ⟨χ,rates.1,rates.2,r.rate p,r.observation.image_hausdorff d live r.contains p,
    iffpos,(r.diffuse_iff p hp).trans iffpos.symm⟩

end CutOverlaps.Components.Realized
