import HolomorphicOverlaps.PlaneAction

/-!
# The simultaneous disk theorem from two analytic profiles

The input is a Koenigs chart for one nonreal contracting multiplier,
together with the two compact limits after insertion of the short inner
word. The cylinder selection and the construction of that chart are not
assumed to be part of the inverse-branch or disk conclusions.

Lists use the convention that the first letter acts first. Every
elementary ratio U⁻¹ V has numerator and denominator of a common
prescribed length. The reverse list exchanges the words and reverses
the order. No extra test disk or restriction to a half-plane is used.
-/

noncomputable section
namespace HolomorphicOverlaps
open AnalyticOverlaps.Field Set Metric Filter Topology

variable {ι κ : Type*} {Ω O D L : Set ℂ} {φ : ι → ℂ → ℂ} {f : List ι} {μ : ℂ}
  {p q : ℕ → List ι} {P Q : MapSeq} {d δ : ℕ → ℂ} {R : ℝ}
  {A : Layout κ} {b : κ → κ} {z : ℂ} {r : ℝ}

def Guarded (L : Set ℂ) (ε : ℝ) (m : ℕ) (w : List (Packet ι)) : Prop :=
  ∀ a ∈ w, a.den.length = m ∧ a.num.length = m ∧
    AnalyticOnNhd ℂ a.act L ∧ AnalyticOnNhd ℂ a.undo L ∧
    InjOn a.act L ∧ InjOn a.undo L ∧ LeftInvOn a.undo a.act L ∧ LeftInvOn a.act a.undo L ∧
    ∀ x ∈ L, ‖a.act x - x‖ < ε ∧ ‖a.undo x - x‖ < ε

theorem Chart.disk_comparisons [Finite κ] (h : Chart Ω φ f μ)
    (hi : ∀ i, InjOn (φ i) Ω) (hs : Profiles O P Q d δ)
    (hr : 0 < R) (hk : closedBall 0 (2 * R) ⊆ O) (hΩ : Ω ⊆ closedBall 0 (R / 2))
    (hl : ∀ j, (p j).length = (q j).length)
    (hp : ∀ᶠ j in atTop, EqOn (P j) (word φ (p j)) Ω ∧ EqOn (Q j) (word φ (q j)) Ω)
    (hd : IsOpen D) (hdL : closure D ⊆ interior L) (hc : IsCompact L) (hL : L ⊆ Ω)
    (hm : ∀ i, MapsTo (φ i) D D) (hB : closedBall z r ⊆ D) (ha : A.Room z r 0)
    (hb : Function.Involutive b) (hn : ∀ s, b s ≠ s) :
    ∃ e > 0, A.Room z r e ∧ ∀ ε > 0, ∀ᶠ m : ℕ in atTop,
      ∃ (W : κ → List (Packet ι)) (c : ℝ), Packet.DiskAction Ω φ D L ε m A b e c W ∧
        ∀ s, Guarded L ε m (W s) := by
  have hsub : D ⊆ L := (subset_closure.trans hdL).trans interior_subset
  have ctx := h.stage hi hs hr hk hΩ hl hp hd hsub hc hL hm
  obtain ⟨i, _⟩ := h.moved
  obtain ⟨e, he, hv, hu⟩ := ctx.disk_action i h.letters hB ha hb hn
  refine ⟨e, he, hv, ?_⟩
  intro ε hε
  filter_upwards [hu ε hε] with m hj
  obtain ⟨W, c, hw⟩ := hj
  refine ⟨W, c, hw, ?_⟩
  intro s a hmem
  have hᵤ := hw.words s a hmem
  exact ⟨hᵤ.denominator, hᵤ.numerator, hᵤ.analytic, hᵤ.reverse, hᵤ.injective,
    hᵤ.injectiveRev, hᵤ.left, hᵤ.right, hw.small hε s a hmem⟩

end HolomorphicOverlaps
