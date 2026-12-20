import HolomorphicOverlaps.PlanePaid

/-!
# The law of return with no graph or cardinality hypotheses

For any finite sample space, the rate in the original analytic chart
pays the same positive entropy cost at each marked cut. The proof uses
the true conditional history. The marked index set need not be an interval.
-/

noncomputable section
namespace HolomorphicOverlaps.Packet
open AnalyticOverlaps.Guard Finset Real

variable {I : Type*} [Fintype I] [DecidableEq I] {w₀ : I → ℝ} {E : I → Prop}

theorem charge {n : ℕ} (C : ℕ → Cut I) (a : ℕ → ℝ)
    (hw₀ : ∀ i, 0 ≤ w₀ i) (ht : ∑ i, w₀ i = 1)
    (hstart : ∃ p, ∀ i, (C 0).past i = p) (hend : ∃ p, ∀ i, E i → (C n).label i = p)
    (hl : 0 < probability w₀ E → ∀ j < n,
      a j ≤ potential (condition w₀ E) w₀ (C (j+1)) - potential (condition w₀ E) w₀ (C j)) :
    probability w₀ E ≤ exp (-(∑ j ∈ Finset.range n, a j) / 2) := by
  rcases le_or_gt (probability w₀ E) 0 with h | hp
  · exact h.trans (exp_pos _).le
  obtain ⟨p, h₁⟩ := hstart
  obtain ⟨q, h₂⟩ := hend
  let U (j : ℕ) := potential (condition w₀ E) w₀ (C j)
  have h₀ : U 0 = 0 := potential_start ht hp p h₁
  have he : U n ≤ -2 * log (probability w₀ E) := potential_end hw₀ ht hp q h₂
  have hs : ∑ j ∈ Finset.range n, a j ≤ ∑ j ∈ Finset.range n, (U (j+1) - U j) :=
    sum_le_sum fun j hj => hl hp j (mem_range.mp hj)
  rw [sum_range_sub, h₀] at hs
  rw [← log_le_iff_le_exp hp]
  linarith

variable {ι κ : Type*} {U : Type} {Ω Δ L K : Set ℂ} {φ : ι → ℂ → ℂ} {H : ℂ → ℂ}
  {A : Layout κ} {b : κ → κ} {W : κ → List (Packet ι)}
  {δ e a α : ℝ} {m M : ℕ} {c : Coding ι U m} {u : Bool → κ}
  [Nonempty I] [Fintype U] [DecidableEq U]
  {v : Calibration Ω Δ L φ H c A b W δ e a α}

theorem Rate.law (g : Rate v u K M) {n : ℕ} {J : Finset ℕ} (C : ℕ → Cut I)
    (hw₀ : ∀ i, 0 ≤ w₀ i) (ht : ∑ i, w₀ i = 1)
    (hstart : ∃ p, ∀ i, (C 0).past i = p) (hend : ∃ p, ∀ i, E i → (C n).label i = p)
    (hJ : J ⊆ Finset.range n)
    (hl : ∀ j < n, Paid Ω K φ c α v.σ M w₀ E (C j) (C (j+1)) (j ∈ J)) :
    probability w₀ E ≤ exp (-(J.card * ((α * v.d)^2 / 16)) / 2) := by
  have hf : (Finset.range n).filter (· ∈ J) = J := by
    ext j
    exact mem_filter.trans ⟨And.right, fun hj => ⟨hJ hj, hj⟩⟩
  have hh := charge C (fun j => if j ∈ J then (α * v.d)^2 / 16 else 0) hw₀ ht
    hstart hend (fun hp j hj => (hl j hj).lower g hw₀ ht hp)
  simpa only [← sum_filter, hf, sum_const, nsmul_eq_mul] using hh

end HolomorphicOverlaps.Packet
