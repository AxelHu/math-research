import HolomorphicOverlaps.PlaneTrial

/-!
# An integer-bit return bound for an arbitrary filtration
-/

noncomputable section
namespace HolomorphicOverlaps.History
open AnalyticOverlaps.Guard Set

variable {ι : Type*} {I U : Type} {Ω O K : Set ℂ} {φ : ι → ℂ → ℂ}
  [Fintype I] [DecidableEq I] [Nonempty I] [DecidableEq U] {w₀ : I → ℝ} {E : I → Prop}
  {p : ℕ → I → I} {R : ℕ → I → ℂ → ℂ} {d k : ℕ → ℕ} {m n M : ℕ} {J : Finset ℕ}
  {c : Coding ι U m} {δ α σ cost : ℝ} {μ : ℕ → ℝ}

theorem Trial.integer (h : Trial Ω O φ c α δ μ w₀ E n J p R d)
    (g : Monitor Ω O K φ) (law : ReturnLaw Ω K φ c α σ M cost)
    (hw : ∀ i, 0 ≤ w₀ i) (ht : (∑ i, w₀ i) = 1)
    (hd : δ ≤ 1/2) (hs : δ ≤ g.slack) (hσ : δ ≤ σ)
    (hM : 0 < M) (hk : ∀ j ≤ n, 0 < k j)
    (hu : ∀ j < n, ((views E (R j) K).card : ℝ) ≤ 2^(k j))
    (hv : ∀ j < n, g.gain^(d j) * (views E (R (j+1)) K).card ≤ (2 : ℝ)^(k (j+1)))
    (hl : ∀ j < n, (2*g.price)^(d j)*k j ≤ k (j+1))
    (hμ : ∀ j < n, (1/2 : ℝ)^(k j) ≤ μ j)
    (hf : ∀ i, E i → ∀ x ∈ closure Ω,
      ‖R n i x - x‖ ≤ (1/2 : ℝ)^(2*(g.width M*k n))) :
    probability w₀ E ≤ Real.exp (-(J.card * cost) / 2) := by
  obtain ⟨C,hC⟩ := h.labels g hd hs k M
  refine law I w₀ E n J C hw ht ?_ (g.last (hk n le_rfl) (hC n le_rfl) hf) h.marked ?_
  · rw [(hC 0 (Nat.zero_le n)).input]
    exact h.start
  intro j hj
  exact g.pay (h.step j hj) (h.state j hj.le) (h.state _ hj) hd hs hσ (h.positive j hj)
    (hC j hj.le) (hC _ hj) (hu j hj) (hv j hj) (hk j hj.le) hM (hl j hj) (hμ j hj)

end HolomorphicOverlaps.History
