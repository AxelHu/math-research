import DependentRotations.WeakWord
import DependentRotations.WeakMixing

/-!
# A common law for the comparison and the Hilbert-space estimate

This is a quantitative statement about the original words of total
length m. The same law, with no dependence on the test vector, is used
both in the pointwise comparison to the source and in the norm bound.
-/

noncomputable section
namespace DependentRotations.Mixing
open Finset MeasureTheory Filter

theorem positive_floor {U : Type*} [Fintype U] {p : U → ℝ}
    (hp : ∀ u, 0 < p u) : ∃ c : ℝ, 0 < c ∧ ∀ u, c ≤ p u := by
  classical
  have h (s : Finset U) : ∃ c : ℝ, 0 < c ∧ ∀ u ∈ s, c ≤ p u := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, one_pos, by simp⟩
    | @insert a s _ ih =>
      obtain ⟨c, hc, hs⟩ := ih
      refine ⟨min (p a) c, lt_min (hp a) hc, ?_⟩
      intro u hu
      rcases mem_insert.mp hu with rfl|hu
      · exact min_le_left _ _
      exact (min_le_right _ _).trans (hs u hu)
  obtain ⟨c, hc, hu⟩ := h univ
  exact ⟨c, hc, fun u => hu u (mem_univ u)⟩

variable {α G E : Type*} [Fintype α] [MeasurableSpace G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {p : List α → ℝ} {C D γ : ℝ} {T : List α → E ≃ₗᵢ[ℝ] E}
  {μ : Measure G} [IsProbabilityMeasure μ] {d : G → G → ℝ} {R : G → E ≃ₗᵢ[ℝ] E}
  {b k : ℕ}

def sourceCost (T : List α → E ≃ₗᵢ[ℝ] E) (p : List α → ℝ) (b N : ℕ) (x : E) :=
  meanCost (blockOp T b 1) (blockWeight p b 1) N
    (prefixMean (blockWeight p b) (blockOp T b)) x

theorem WordSource.mixing (h : WordSource p C) (hf : ∀ w, 0 < p w)
    (hb : 0 < b) (hk : 0 < k) (hT : OutsideFirst T)
    (hR : ∀ w, Normalizes μ R d (T w).symm)
    (hγ : 0 < γ) (hD : 0 ≤ D)
    (hdrop : ∀ N : ℕ, 0 < N → ∀ y, sourceCost T p b N y ≤ D * (N:ℝ)^(-γ) * ‖y‖^2)
    (a K B : ℝ)
    (hn : ∀ᶠ m : ℕ in atTop, ∃ M : ℕ, (M:ℝ) ≤ K * Real.log m ^ a ∧
      RatioNet (blockOp T b 1) (orbitAction R) d M ((m:ℝ)^(-B))) :
    ∀ᶠ m : ℕ in atTop, Weights (cutLaw p b k m) ∧
      (∀ w : Fin m → α, (C^(2*k))⁻¹ * marginal p m w ≤ cutLaw p b k m w ∧
        cutLaw p b k m w ≤ C^(2*k) * marginal p m w) ∧
      ∀ L : ℝ, 0 ≤ L → ∀ x, CenteredOrbit μ (orbitAction R) d x L →
        ‖adjMean (cutLaw p b k m) (wordOp T m) x‖ ≤
          (m:ℝ)^(-((k:ℝ)*γ/4)) * ‖x‖ + 2 * (m:ℝ)^(-B) * L := by
  obtain ⟨c, hc, hmin⟩ := positive_floor (p := blockWeight p b 1)
    (fun _ => hf _)
  have hs := mixed_eventually (T := blockOp T b) (p := blockWeight p b)
    hb hk (fun j => h.weights (b*j)) h.weights hc hmin
    (fun _ _ => hR _) hγ hD hdrop a K B hn (wordOp T)
  filter_upwards [eventually_ge_atTop (b*k), hs] with m hm hmix
  have hN := Nat.div_pos hm (Nat.mul_pos hb hk)
  obtain ⟨hw, hcomp⟩ := h.compare b k m hN
  refine ⟨hw, hcomp, ?_⟩
  intro L hL x hx
  rw [h.cutLaw_op hT b k m hN x]
  exact hmix.2 L hL x hx

end DependentRotations.Mixing
