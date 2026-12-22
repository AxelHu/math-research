import EntropySubgroups.Circle.Processing
import EntropySubgroups.Information.Condition

/-!
# A short arc bounds all coarse observations

It is enough for the arc to carry half the mass. Revealing membership
in this event costs at most one bit in the doubling comparison.
-/

noncomputable section

open Finset MeasureTheory ProbabilityTheory Real
open EntropyIncrements.Gauss
namespace EntropySubgroups.Circle
open Heat

variable {Ω G : Type*} [Fintype Ω] [AddCommGroup G]

theorem short_arc (w : Ω → ℝ) (Y : Ω → G)
    (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1)
    (χ : G →+ Torus) (L : ℝ) (hy : ∀ i j, ‖χ (Y i - Y j)‖ ≤ exp (-L)) :
    h w (fun i => repr₁ (χ (Y i))) L - noiseH L ≤ 1 := by
  obtain ⟨j⟩ := alphabet_nonempty w hs
  rw [← h_translate w _ L (repr₁ (χ (Y j)))]
  have he (i : Ω) : ((repr₁ (χ (Y i)) - repr₁ (χ (Y j)) : ℝ) : Torus) =
      (repr₁ (χ (Y i - Y j)) : Torus) := by
    rw [AddCircle.coe_sub, repr₁_eq, repr₁_eq, repr₁_eq, map_sub]
  rw [h_congr (Z := fun i => repr₁ (χ (Y i - Y j))) w he]
  exact h_sub_noiseH_le_one w _ hw hs L fun i => by
    rw [repr₁_norm]
    exact hy i j

theorem coarse [DecidableEq G] (w : Ω → ℝ) (Y : Ω → G)
    (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1)
    (U : Ω → ℝ) (χ : G →+ Torus) (hu : ∀ i, (U i:Torus) = χ (Y i))
    (L : ℝ) (A : Finset G) (ha : ∀ a ∈ A, ∀ b ∈ A, ‖χ (a-b)‖ ≤ exp (-L))
    (hA : 1/2 ≤ ∑ i, if Y i ∈ A then w i else 0) :
    h w U L - noiseH L ≤ 2 * doubling w Y + 3 := by
  rw [← sum_filter] at hA
  obtain ⟨Ξ, _, v, W, hv, ht, hW, hg, -⟩ := condition_half w Y hw hs A hA
  let V := fun j => repr₁ (χ (W j))
  have hf := h_part_le w v U V hw hs hv ht Y W χ hu (fun _ => repr₁_eq _) L
  have hl := short_arc v W hv ht χ L (fun i j => ha _ (hW i) _ (hW j))
  dsimp only [V] at hf
  linarith only [hl, hf, hg]

end EntropySubgroups.Circle
