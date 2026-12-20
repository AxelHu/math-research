import HolomorphicOverlaps.PlaneCalibrated

/-!
# Conditional returns from uncharted original histories

No auxiliary label representatives, witnessed pairs, comparison
arrows or relative entropy bounds are required as hypotheses.
The remaining analytic input is the two-loop test.
-/

noncomputable section
namespace HolomorphicOverlaps.Packet
open AnalyticOverlaps.Field AnalyticOverlaps.Guard Set Metric Filter Topology

variable {ι κ I : Type*} {U : Type} {Ω Δ L K : Set ℂ} {φ : ι → ℂ → ℂ} {H : ℂ → ℂ}
  {A : Layout κ} {b : κ → κ} {W : κ → List (Packet ι)}
  {δ e a α : ℝ} {m : ℕ} {c : Coding ι U m}
  [Fintype I] [DecidableEq I] [Fintype U] [DecidableEq U]
  {w₀ : I → ℝ} {E : I → Prop} {C N : Cut I} {u : Bool → κ}

inductive History (v : Calibration Ω Δ L φ H c A b W δ e a α)
    (K : Set ℂ) (u : Bool → κ) (w₀ : I → ℝ) (E : I → Prop)
    (C N : Cut I) (active : Prop) : Prop where
  | unmarked (h : ¬ active) {V : Type} [Fintype V] [DecidableEq V]
      (T : Transition w₀ E C N V)
  | marked (T : Transition w₀ E C N U) (hmin : ∀ i, α ≤ T.q i)
      (P Q : I → ℂ → ℂ) (ε t : ℝ) (r : ℕ)
      (hs : Realized T Ω (c.map φ) P Q v.σ ε)
      (hm : ∀ i, E i → Moves Ω K (Q i) t)
      (hR : 2 ^ r * Fintype.card I < 3 ^ r)
      (ht : Test I (H '' Ω) (H '' K) A b W e v.η (v.M * (v.upper * ε)) (v.lower * t) u r)

variable {v : Calibration Ω Δ L φ H c A b W δ e a α}

omit [Fintype U] in
theorem History.slice {active : Prop} (h : History v K u w₀ E C N active) (hk : K ⊆ Ω) :
    Slice w₀ E C N active (H '' Ω) L (reindex Δ H φ) c A b W e α v.η v.M u := by
  cases h with
  | unmarked hn T => exact .unmarked hn T
  | marked T hmin P Q ε t r hs hm hR ht =>
    obtain ⟨S, R, hr, hc, he⟩ := hs.chart v.domain v.chart v.chart_bounds v.bounds.control
    refine .marked T hmin S R _ _ _ r hc he hR ?_
    intro F hf hi
    exact ht F R hi hc fun s y hy =>
      hr.moves hs.output hm hk v.chart_bounds v.chart v.domain.sub y (hf s y hy)

theorem Calibration.history_bound [Nonempty I] (v : Calibration Ω Δ L φ H c A b W δ e a α)
    {k : ℕ} {J : Finset ℕ} (C : ℕ → Cut I)
    (hk : K ⊆ Ω) (hw₀ : ∀ i, 0 ≤ w₀ i) (ht : ∑ i, w₀ i = 1)
    (hstart : ∃ p, ∀ i, (C 0).past i = p) (hend : ∃ p, ∀ i, E i → (C k).label i = p)
    (hJ : J ⊆ Finset.range k)
    (hl : ∀ j < k, History v K u w₀ E (C j) (C (j+1)) (j ∈ J)) :
    probability w₀ E ≤ Real.exp (-(J.card * ((α * v.d) ^ 2 / 16)) / 2) :=
  v.bounds.return_bound (u := u) v.guard v.action C hw₀ ht hstart hend hJ
    (fun j hj => (hl j hj).slice hk)

end HolomorphicOverlaps.Packet
