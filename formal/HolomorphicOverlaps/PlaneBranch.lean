import HolomorphicOverlaps.PlaneArena

/-!
# All states have witnessed support, including reversals and loops
-/

noncomputable section
namespace HolomorphicOverlaps.Ports
open AnalyticOverlaps.Guard DistinctPressure.Nonbacktracking Finset

variable {I κ : Type*} [Fintype I] {b : κ → κ} {u : Bool → κ}
  (h : Ports b u) (F : κ → PartialEquiv I I) {T : Finset I}

def arena (hi : ∀ s, F (b s) = (F s).symm) (hc : (h.oriented F).Core T) :
    Arena ((h.oriented F).State T) I κ b F where
  label a := (h.oriented F).tag a.val
  base a := (h.oriented F).dst a.val
  join := Graph.Next
  wide a := 3 ≤ (h.oriented F).degree T ((h.oriented F).src a.val)
  active a := by
    obtain ⟨hs, he⟩ := h.edge F hi _ a.active
    rw [← he]
    exact (F _).map_source hs
  step := by
    intro i j hij
    obtain ⟨hs, he⟩ := h.edge F hi _ j.active
    rw [hij.joined] at hs he
    refine ⟨?_, hs, he⟩
    intro hb
    apply hij.new
    change (h.oriented F).tag j.val = b ((h.oriented F).tag i.val)
    rw [hb, h.inverse _]
  forward := hc.next
  backward := Darts.prev hc
  two := Darts.two
  early := Darts.early hc

theorem branch (hi : ∀ s, F (b s) = (F s).symm)
    {w : I → ℝ} (hw : ∀ y, 0 ≤ w y) (h₁ : ∑ y, w y = 1)
    (hl : ∀ s, loss (F (u s)) w w ≤ 1/10) :
    ∃ T, Nonempty ((h.oriented F).State T) ∧ Nonempty (Arena ((h.oriented F).State T) I κ b F) := by
  obtain ⟨T, hc⟩ := h.heavy F hw h₁ hl
  exact ⟨T, hc.start, ⟨h.arena F hi hc⟩⟩

end HolomorphicOverlaps.Ports
