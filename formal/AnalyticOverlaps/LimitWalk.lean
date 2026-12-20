import AnalyticOverlaps.LimitConcatenation

/-! The existence of the random walk entropy rate and the upper
bound in Section 9, with no convergence hypothesis on product entropy. -/

noncomputable section
namespace AnalyticOverlaps.Limit
open AnalyticOverlaps.Slot Finset Filter
open scoped Classical Topology

variable {Λ : Type} {A : ℕ → Type} {π : ∀ n, Row Λ n → A n}

/-- A pair of exact products determines the concatenated product. -/
def Concatenates (π : ∀ n, Row Λ n → A n) : Prop :=
  ∀ m n, Refines (pairLabel (π m) (π n) ∘ splitWord Λ m n) (π (m+n))

variable [Fintype Λ] {p : Λ → ℝ}

theorem walk_subadditive (hp : ∀ i, 0 < p i) (hp1 : ∑ i, p i = 1)
    (hc : Concatenates π) : Subadditive (walkInfo p π) := by
  intro m n
  refine (info_mono (wordLaw_pos hp (m+n)) (hc m n)).trans_eq ?_
  have h : info (wordLaw p (m+n)) (pairLabel (π m) (π n) ∘ splitWord Λ m n) =
      info (push (splitWord Λ m n) (wordLaw p (m+n))) (pairLabel (π m) (π n)) :=
    (push_entropy (splitWord Λ m n) (wordLaw p (m+n)) (pairLabel (π m) (π n))
      (fun _ => ())).symm
  rw [h, splitWord_law]
  exact pair_info (wordLaw_pos hp m) (wordLaw_total hp1 m)
    (wordLaw_pos hp n) (wordLaw_total hp1 n) _ _

theorem walk_converges (hp : ∀ i, 0 < p i) (hp1 : ∑ i, p i = 1)
    (hc : Concatenates π) :
    Tendsto (fun n : ℕ => walkInfo p π n / n) atTop
      (𝓝 (walk_subadditive hp hp1 hc).lim) := by
  apply Subadditive.tendsto_lim
  refine ⟨0, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact div_nonneg (info_nonneg (wordLaw_pos hp n) (π n)) (Nat.cast_nonneg n)

variable [Nonempty Λ] [∀ n, Fintype (A n)] [∀ n, MetricSpace (A n)]
variable {a K ℓ : ℕ} {joins : Joins Λ A K}
variable {δ γ c C J D χ : ℝ} {e : ℕ → ℝ}

/-- Entropy of the nth product divided by n converges, and the limit
is at most D χ. The conclusion uses the same limiting value twice. -/
theorem walk_bound (hπ : ∀ n, Function.Surjective (π n))
    (hp : ∀ i, 0 < p i) (hp1 : ∑ i, p i = 1)
    (hconcat : Concatenates π)
    (ha : K+1 ≤ a) (hγ : 0 ≤ γ) (hr : 4 * γ * ℓ * Real.log 2 ≤ δ)
    (hrate : 2 * bitLog (Fintype.card Λ) + bitLog (1/leastMass p) + 4 ≤ γ*K)
    (hfit : ∀ n r, Fits (π n) (π _) (joins n r))
    (hg : ∀ᶠ n in atTop, ∀ r, ReturnGraphs p (π n) a r ℓ δ (joins n r))
    (hi : InitialInput p π a (D*χ))
    (he : Antitone e) (he0 : Tendsto e atTop (𝓝 0))
    (hc : 0 < c) (hC : 0 ≤ C) (hJ : 0 ≤ J)
    (hbudget : CubeBudget p π e c C J) :
    ∃ hRW : ℝ, Tendsto (fun n : ℕ => walkInfo p π n / n) atTop (𝓝 hRW) ∧ hRW ≤ D*χ := by
  have hwalk := walk_converges hp hp1 hconcat
  exact ⟨_, hwalk, graph_rate hπ hp hp1 hwalk ha hγ hr hrate
    hfit hg hi he he0 hc hC hJ hbudget⟩

end AnalyticOverlaps.Limit
