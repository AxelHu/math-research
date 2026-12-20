import DependentRotations.WeakCut
import DependentRotations.WeakOrbit

/-!
# Independent repetitions of a random cut

The additive error is bounded by twice the one-step error for a
contraction factor at most one half. The remaining outside operator is
only required to be a contraction, not to have an independent error bound.
-/

noncomputable section
namespace DependentRotations.Mixing
open MeasureTheory

variable {E : Type*} [NormedAddCommGroup E]

/-- A geometric bound on an invariant set, with a fixed additive error. -/
theorem iterate_bound {P : E → Prop} {S : E → E} {b ε : ℝ}
    (hb : 0 ≤ b) (hb' : b ≤ 1/2) (he : 0 ≤ ε)
    (hs : ∀ y, P y → P (S y))
    (hs' : ∀ y, P y → ‖S y‖ ≤ b * ‖y‖ + ε) {x : E} (hx : P x) (k : ℕ) :
    P (S^[k] x) ∧ ‖S^[k] x‖ ≤ b^k * ‖x‖ + 2 * ε := by
  induction k with
  | zero =>
    rw [Function.iterate_zero_apply, pow_zero, one_mul]
    exact ⟨hx, le_add_of_nonneg_right (by positivity)⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ']
    refine ⟨hs _ ih.1, (hs' _ ih.1).trans ?_⟩
    refine (add_le_add_left (mul_le_mul_of_nonneg_left ih.2 hb) ε).trans ?_
    linarith only [mul_le_mul_of_nonneg_right hb' he]

variable {G : Type*} [MeasurableSpace G] [NormedSpace ℝ E]
  {μ : Measure G} {R : G → E ≃ₗᵢ[ℝ] E} {d : G → G → ℝ}
  {L : ℝ} {N : ℕ} {A : ℕ → E → E}

/-- The same Lipschitz bound and mean zero survive the operator. -/
def Preserves (μ : Measure G) (R : G → E ≃ₗᵢ[ℝ] E) (d : G → G → ℝ) (L : ℝ)
    (S : E → E) : Prop :=
  ∀ y, CenteredOrbit μ (orbitAction R) d y L →
    CenteredOrbit μ (orbitAction R) d (S y) L

theorem preserves_cut (hN : 0 < N) (hA : ∀ j ≤ N, Preserves μ R d L (A j)) :
    Preserves μ R d L (cutMean N A) := by
  intro x hx
  refine CenteredOrbit.uniform hN _ ?_
  intro i hi
  exact hA (N - (i+1)) (Nat.sub_le _ _) _ (hA (i+1) hi x hx)

variable {U : Type*} [Fintype U] [IsProbabilityMeasure μ] [CompleteSpace E]
  {T : U → E ≃ₗᵢ[ℝ] E} {p : U → ℝ} {M : ℕ} {c δ D b : ℝ}

theorem RatioNet.iterated_cut (hn : RatioNet T (orbitAction R) d M δ)
    (hc : 0 < c) (hp : ∀ u, c ≤ p u) (hN : 0 < N)
    (hA : ∀ j < N, ∀ y, ‖A j y‖ ≤ ‖y‖)
    (hP : ∀ j ≤ N, Preserves μ R d L (A j))
    (hdrop : ∀ y, CenteredOrbit μ (orbitAction R) d y L →
      meanCost T p N A y ≤ D * ‖y‖^2)
    (hδ : 0 ≤ δ) (hL : 0 ≤ L) (hb : cutFactor M c D ≤ b) (hb' : b ≤ 1/2)
    {x : E} (hx : CenteredOrbit μ (orbitAction R) d x L) (k : ℕ) :
    ‖(cutMean N A)^[k] x‖ ≤ b^k * ‖x‖ + 2 * δ * L := by
  have hstep : ∀ y, CenteredOrbit μ (orbitAction R) d y L →
      ‖cutMean N A y‖ ≤ b * ‖y‖ + δ * L := by
    intro y hy
    have hz := hn.cut_from_cost hc hp hN hA
      (fun i hi => hP (i+1) hi y hy) hL (hdrop y hy)
    exact hz.trans (add_le_add_left (mul_le_mul_of_nonneg_right hb (norm_nonneg _)) _)
  rw [mul_assoc 2 δ L]
  exact (iterate_bound ((cutFactor_nonneg M c D).trans hb) hb' (mul_nonneg hδ hL)
    (preserves_cut hN hP) hstep hx k).2

theorem RatioNet.final_bound (hn : RatioNet T (orbitAction R) d M δ)
    (hc : 0 < c) (hp : ∀ u, c ≤ p u) (hN : 0 < N)
    (hA : ∀ j < N, ∀ y, ‖A j y‖ ≤ ‖y‖)
    (hP : ∀ j ≤ N, Preserves μ R d L (A j))
    (hdrop : ∀ y, meanCost T p N A y ≤ D * ‖y‖^2)
    (hδ : 0 ≤ δ) (hL : 0 ≤ L) (hb : cutFactor M c D ≤ b) (hb' : b ≤ 1/2)
    {x : E} (hx : CenteredOrbit μ (orbitAction R) d x L) (k : ℕ)
    (B : E → E) (hB : ∀ y, ‖B y‖ ≤ ‖y‖) :
    ‖B ((cutMean N A)^[k] x)‖ ≤ b^k * ‖x‖ + 2 * δ * L :=
  (hB _).trans (hn.iterated_cut hc hp hN hA hP (fun y _ => hdrop y)
    hδ hL hb hb' hx k)

end DependentRotations.Mixing
