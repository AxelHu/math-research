module
public import CommutingLifts.CutWallsDifferences
public import CommutingLifts.SpringerCutsSwaps

/-!
# A general minimum-cost exchange, incidence degree bound and excess identity
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace CutWalls

open Finset
open scoped Classical

namespace Weyl
open SpringerCuts.Prefix

variable {u : ℕ → ℤ} {w : ℕ → ℕ} {k a b : ℕ}

/-- At the first unclipped wall, every crossing has the same two endpoints. -/
theorem endpoints (hu : StrictAnti u) (hw : Function.Injective w)
    (hc : cost u w (k+1) ≤ u k - u (k+1))
    (ha : a ∈ missing w (k+1)) (hb : b ∈ extra w (k+1)) :
    a = k ∧ b = k+1 ∧ cost u w (k+1) = u k - u (k+1) := by
  have he := (cross hu hw ha hb)
  have l := mem_range.mp (mem_sdiff.mp ha).1
  have r := mt mem_range.mpr (mem_sdiff.mp hb).2
  have hl := hu.antitone (show a ≤ k by omega)
  have hr := hu.antitone (show k+1 ≤ b by omega)
  have h₁ : u a = u k := by omega
  have h₂ : u b = u (k+1) := by omega
  exact ⟨hu.injective h₁, hu.injective h₂, by omega⟩

theorem exchange (hu : StrictAnti u) (hw : Function.Injective w)
    (hc : cost u w (k+1) ≤ u k - u (k+1)) (hm : moved w (k+1)) :
    missing w (k+1) = {k} ∧ extra w (k+1) = {k+1} ∧ cost u w (k+1) = u k - u (k+1) := by
  obtain ⟨⟨a, ha⟩, b, hb⟩ := changes hw hm
  obtain ⟨rfl, rfl, hh⟩ := endpoints hu hw hc ha hb
  refine ⟨?_, ?_, hh⟩
  · ext i
    rw [mem_singleton]
    exact ⟨fun hi => (endpoints hu hw hc hi hb).1, fun e => e.symm ▸ ha⟩
  · ext i
    rw [mem_singleton]
    exact ⟨fun hi => (endpoints hu hw hc ha hi).2.1, fun e => e.symm ▸ hb⟩

theorem adjacent (hu : StrictAnti u) (hw : Function.Injective w)
    (hc : cost u w (k+1) ≤ u k - u (k+1))
    (hd : cost u w (k+2) ≤ u (k+1) - u (k+2)) (hm : moved w (k+1)) :
    ¬ moved w (k+2) := by
  intro hn
  have ha : k+1 ∈ extra w (k+1) := by rw [(exchange hu hw hc hm).2.1]; simp
  have hb : k+1 ∈ missing w (k+2) := by rw [(exchange hu hw hd hn).1]; simp
  exact (mem_sdiff.mp hb).2 ((image_mono w (range_mono (Nat.le_succ _)))
    (mem_sdiff.mp ha).1)

/-- The moving first entry in the shifted list can pass at most t-2 positions. -/
theorem bott_bound (p t : ℕ) (v : ℕ → ℤ)
    (h : ∀ j ≠ 0, v j < v 0) :
    ((range p).filter fun j => j ≠ 0 ∧ v 0 - t < v j - j).card ≤ t - 2 := by
  apply le_trans _ (show (Ico 1 (t-1)).card ≤ t-2 by rw [Nat.card_Ico]; omega)
  apply card_le_card
  intro j hj
  obtain ⟨_, h₀, h₁⟩ := mem_filter.mp hj
  have := h j h₀
  rw [mem_Ico]
  omega

theorem excess (b bL bR e eL eR b' e' : ℕ)
    (hw : b' = b + bL*bR)
    (hq : b'+e' = (b+e)+(bL+eL)*(bR+eR)) :
    e' = e + eL*bR + bL*eR + eL*eR := by
  rw [hw, add_mul, mul_add, mul_add] at hq
  omega

end Weyl

end CutWalls

end
end CommutingLifts
