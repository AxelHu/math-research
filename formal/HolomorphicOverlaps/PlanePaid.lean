import HolomorphicOverlaps.PlaneRate

/-!
# Original histories with no assumed graph-theoretic obstruction

A different positive precision index may be used at every marked
step. The two scales are tested directly on the uncharted states.
-/

noncomputable section
namespace HolomorphicOverlaps.Packet
open AnalyticOverlaps.Guard Set

variable {ι κ I : Type*} {U : Type} {Ω Δ L K : Set ℂ} {φ : ι → ℂ → ℂ} {H : ℂ → ℂ}
  {A : Layout κ} {b : κ → κ} {W : κ → List (Packet ι)}
  {δ e a α : ℝ} {m k M : ℕ} {c : Coding ι U m} {u : Bool → κ}
  [Fintype I] [DecidableEq I] [DecidableEq U] {w₀ : I → ℝ} {E : I → Prop}
  {C N : Cut I} {T : Transition w₀ E C N U} {P Q : I → ℂ → ℂ}
  {v : Calibration Ω Δ L φ H c A b W δ e a α}

lemma Rate.incompatible (g : Rate v u K M)
    (hs : Realized T Ω (c.map φ) P Q v.σ ((1/2 : ℝ)^(M*k)))
    (hm : ∀ i, E i → Moves Ω K (Q i) ((1/2 : ℝ)^k)) (hk : 0 < k) :
    Prevents T W c u := by
  obtain ⟨ports, he, hη, hK, p, r, ha, pw, hh⟩ := g
  obtain ⟨j, hj, h₁, h₂⟩ := hh k hk
  exact v.prevents pw ports ha he hη hK hs hm hj h₁ h₂

variable [Fintype U]

inductive Paid (Ω K : Set ℂ) (φ : ι → ℂ → ℂ) (c : Coding ι U m)
    (α σ : ℝ) (M : ℕ) (w₀ : I → ℝ) (E : I → Prop)
    (C N : Cut I) (active : Prop) : Prop where
  | other (h : ¬ active) {V : Type} [Fintype V] [DecidableEq V]
      (T : Transition w₀ E C N V)
  | marked (T : Transition w₀ E C N U) (hmin : ∀ i, α ≤ T.q i)
      (P Q : I → ℂ → ℂ) (k : ℕ) (hk : 0 < k)
      (hs : Realized T Ω (c.map φ) P Q σ ((1/2 : ℝ)^(M*k)))
      (hm : ∀ i, E i → Moves Ω K (Q i) ((1/2 : ℝ)^k))

theorem Paid.lower [Nonempty I] {active : Prop} [Decidable active]
    (h : Paid Ω K φ c α v.σ M w₀ E C N active) (g : Rate v u K M)
    (hw₀ : ∀ i, 0 ≤ w₀ i) (ht : ∑ i, w₀ i = 1) (hp : 0 < probability w₀ E) :
    (if active then (α * v.d)^2 / 16 else 0) ≤
      potential (condition w₀ E) w₀ N - potential (condition w₀ E) w₀ C := by
  cases h with
  | other hn T =>
    rw [if_neg hn]
    exact (stepCost_nonneg T.pred (joint_nonneg (condition_nonneg hw₀ hp)
      T.symbol N.label) T.pos).trans (T.step_le hw₀ ht hp)
  | marked T hmin P Q k hk hs hm =>
    refine le_trans ?_ ((g.incompatible hs hm hk).increment v.bounds.threshold hmin hw₀ ht hp)
    split
    · exact le_rfl
    · positivity

end HolomorphicOverlaps.Packet
