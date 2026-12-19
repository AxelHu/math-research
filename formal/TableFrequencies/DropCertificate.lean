import TableFrequencies.DropBoxes

/-! A monotone check at five upper corners covers all 729 local competitors. -/

namespace TableFrequencies.Steps
open TableFrequencies.Grid

def dominates (lo hi : Point) : Bool :=
  shifts.all fun v => decide (initial lo+2 ≤ score 1 hi v)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem verified_boxes :
    dominates origin t₀ = true ∧
    dominates ⟨0,-B,0⟩ t₁ = true ∧
    dominates ⟨0,-B,0⟩ t₂ = true ∧
    dominates ⟨0,0,-B⟩ t₃ = true ∧
    dominates ⟨-B,0,0⟩ t₄ = true := by
  decide +kernel

theorem sufficient {u lo hi : Point} (h : Box u lo hi) (hc : dominates lo hi = true) :
    Drop u := by
  intro v hv
  simp only [dominates,List.all_eq_true,decide_eq_true_eq] at hc
  have hr := hc v ((mem_shifts v).mpr hv)
  have ha := score_anti h.1 0 origin
  rw [score_origin,score_origin] at ha
  exact (add_le_add ha (le_refl (2 : ℤ))).trans (hr.trans (score_anti h.2 1 v))

theorem InBoxes.drop {u : Point} (h : InBoxes u) : Drop u := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := verified_boxes
  rcases h with h | h | h | h | h
  · exact sufficient h h₀
  · exact sufficient h h₁
  · exact sufficient h h₂
  · exact sufficient h h₃
  · exact sufficient h h₄

theorem drop_iff_boxes (u : Point) : Drop u ↔ InBoxes u :=
  ⟨fun h => h.five.boxes, InBoxes.drop⟩

theorem drop_iff_five (u : Point) : Drop u ↔ Five u :=
  ⟨Drop.five, fun h => h.boxes.drop⟩

theorem five_certifies_anchor {u : Point} (h : Five u) :
    initial u ≤ 1 ∧ (∀ v, Small v → initial u ≤ score 0 u v) ∧
    score 1 u origin = initial u+2 ∧ (∀ v, Small v → initial u+2 ≤ score 1 u v) := by
  have hd := (drop_iff_five u).mpr h
  exact ⟨h.budget.2,hd.anchor.1,hd.anchor.2,hd⟩

end TableFrequencies.Steps
