import DependentRotations.WeakMean
import DependentRotations.WeakVariation

/-!
# From a square-discrepancy estimate to contraction at a random cut

The two spaces can differ: the alternating projections live on a space
of functions on full words, whereas the averaged operators act on E.
-/

noncomputable section
namespace DependentRotations.Mixing
open Finset MeasureTheory WeakFourth

/-- Multiplicative factor from a length-M net and the normalized discrepancy D. -/
def cutFactor (M : ℕ) (c D : ℝ) : ℝ := 2 * (M:ℝ) / Real.sqrt c * Real.sqrt D

theorem cutFactor_nonneg (M : ℕ) (c D : ℝ) : 0 ≤ cutFactor M c D := by
  unfold cutFactor
  positivity

variable {U G E : Type*} [Fintype U] [MeasurableSpace G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {μ : Measure G} [IsProbabilityMeasure μ] {R : G → E → E} {d : G → G → ℝ}
  {T : U → E ≃ₗᵢ[ℝ] E} {p : U → ℝ} {M N : ℕ} {c L δ D : ℝ} {A : ℕ → E → E}

/-- The estimate in terms of the normalized mean square alone. -/
theorem RatioNet.cut_from_cost (hn : RatioNet T R d M δ) (hc : 0 < c)
    (hp : ∀ u, c ≤ p u) (hN : 0 < N)
    (hA : ∀ j < N, ∀ y, ‖A j y‖ ≤ ‖y‖) {x : E}
    (horb : ∀ i < N, CenteredOrbit μ R d (A (i+1) x) L) (hL : 0 ≤ L)
    (hdrop : meanCost T p N A x ≤ D * ‖x‖ ^ 2) :
    ‖cutMean N A x‖ ≤ cutFactor M c D * ‖x‖ + δ * L := by
  refine (hn.cut_bound hc hp hN hA horb hL).trans ?_
  have h := Real.sqrt_le_sqrt hdrop
  rw [Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h
  rw [cutFactor, mul_assoc]
  exact add_le_add_left (mul_le_mul_of_nonneg_left h (by positivity)) _

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {ρ : ℝ}

omit [CompleteSpace E] in
/-- A discrepancy computed with the actual projection increments. -/
theorem cost_from_projections (Lft Rgt K : ℕ → Submodule ℝ V)
    [∀ i, (Lft i).HasOrthogonalProjection] [∀ i, (Rgt i).HasOrthogonalProjection]
    [∀ i, (K i).HasOrthogonalProjection]
    (hN : 0 < N) (hr : |ρ| < 1)
    (hl : ∀ i j, i ≤ j → j ≤ N → Lft i ≤ Lft j)
    (hrg : ∀ i j, i ≤ j → j ≤ N → Rgt j ≤ Rgt i)
    (hclose : ∀ i ≤ N,
      ‖((Lft i).starProjection * (Rgt i).starProjection)^depth N - (K i).starProjection‖
        ≤ ρ^depth N)
    {x : E} (v : V) (hv : ‖v‖ = ‖x‖)
    (he : ∀ i < N, cost T p (A (i+1) x) (A i x) =
      ‖(K (i+1)).starProjection v - (K i).starProjection v‖^2) :
    meanCost T p N A x ≤ 49152 * (N:ℝ)^(-exponent ρ) * ‖x‖^2 := by
  have h := projection_power_mean Lft Rgt K hN hr hl hrg hclose v
  rw [hv] at h
  unfold meanCost
  rw [sum_congr rfl (fun i hi => he i (mem_range.mp hi))]
  exact h

theorem RatioNet.cut_from_projections (hn : RatioNet T R d M δ) (hc : 0 < c)
    (hp : ∀ u, c ≤ p u) (hN : 0 < N)
    (hA : ∀ j < N, ∀ y, ‖A j y‖ ≤ ‖y‖) {x : E}
    (horb : ∀ i < N, CenteredOrbit μ R d (A (i+1) x) L) (hL : 0 ≤ L)
    (Lft Rgt K : ℕ → Submodule ℝ V)
    [∀ i, (Lft i).HasOrthogonalProjection] [∀ i, (Rgt i).HasOrthogonalProjection]
    [∀ i, (K i).HasOrthogonalProjection]
    (hr : |ρ| < 1)
    (hl : ∀ i j, i ≤ j → j ≤ N → Lft i ≤ Lft j)
    (hrg : ∀ i j, i ≤ j → j ≤ N → Rgt j ≤ Rgt i)
    (hclose : ∀ i ≤ N,
      ‖((Lft i).starProjection * (Rgt i).starProjection)^depth N - (K i).starProjection‖
        ≤ ρ^depth N)
    (v : V) (hv : ‖v‖ = ‖x‖)
    (he : ∀ i < N, cost T p (A (i+1) x) (A i x) =
      ‖(K (i+1)).starProjection v - (K i).starProjection v‖^2) :
    ‖cutMean N A x‖ ≤ cutFactor M c (49152 * (N:ℝ)^(-exponent ρ)) * ‖x‖ + δ * L :=
  hn.cut_from_cost hc hp hN hA horb hL
    (cost_from_projections Lft Rgt K hN hr hl hrg hclose v hv he)

end DependentRotations.Mixing
