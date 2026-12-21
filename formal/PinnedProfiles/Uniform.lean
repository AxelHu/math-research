import PinnedProfiles.Observation

/-! The finite contribution is uniform in the root, probability space and all trees on the block. -/

noncomputable section
open Finset SpreadProjections
open scoped Classical

namespace PinnedProfiles


open Real Filter

/-- The cutoff in l only depends on the displayed numerical parameters.
In particular no finite sample space or tree is selected before the cutoff. -/
theorem eventual_energy (Γ : Type*) [Fintype Γ] {B d κ v s δ ζ C : ℝ} {c P : ℕ}
    (G : Gaps d v s δ ζ c) (hB : 0 < B) (hk : 0 ≤ κ) (hc : 0 ≤ C)
    (hp : (gridCost Γ:ℝ)+9+C ≤ P) :
    ∀ᶠ l : ℕ in atTop, ∀ n : ℕ, 2^l ≤ n →
      let D₀ := rootDepth ζ l
      let m := microTime B l
      let J := (n-D₀)/width c m
      ∀ (Ω I H K : Type*) [Fintype Ω] [Fintype I] [Fintype H] [Fintype K]
        (T : Tilt Ω I J) (R : Γ → ReverseTree Ω H K J (width c m)) (noise : Ω → Prop),
        BandInput T R noise n D₀ d κ v s δ ζ C P →
        T.delta < exp (-((n:ℝ) ^ (2/3:ℝ))) ∧
        ∀ (M : ℝ), 0 ≤ M → ∀ Y : Ω → ℝ, (∀ x, T.E x → (Y x)^2 ≤ M^2 * T.A 0 x) →
          T.μ.ev (fun x => if T.E x then |Y x| else 0) ≤ M * exp (-√(n:ℝ)) := by
  have hz : ζ ≤ 1 := by linarith only [G.tiny]
  filter_upwards [blocks_eventual κ c hB G.pos hz G.dim (power_min hc hp)] with l hl
  intro n hn D₀ m J Ω I H K inst₁ inst₂ inst₃ inst₄ T R noise F
  exact ⟨moving_energy T R (hl n hn) G hk hc hp F,
    fun _ hm Y hy => observed T R (hl n hn) G hk hc hp F hm Y hy⟩

end PinnedProfiles
