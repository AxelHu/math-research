module
public import CommutingLifts.CommutingLeavesNewton

/-!
# Recovering adjacency from finitely many ordinary and doubled trace multiplicities
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace CommutingLeaves

open Finset
open scoped Classical

namespace Reconstruction

variable {V Ω : Type*} (G : SimpleGraph V) (x : V) (col : Ω → V)

/-- A single additional occurrence of colour y. -/
def duplicate (y : V) : Option Ω → V
  | none => y
  | some o => col o

theorem more_cover {y : V} (hc : Covers x col) (h : y ≠ x) :
    Covers x (duplicate col y) where
  avoids
    | none => h
    | some o => hc.avoids o
  onto z hz := by
    obtain ⟨o,ho⟩ := hc.onto z hz
    exact ⟨some o,ho⟩

variable {G x col} {y : V}

def extra (ha : G.Adj y x) :
    Anchor G x (duplicate col y) ≃ Option (Anchor G x col) where
  toFun
    | ⟨none,_⟩ => none
    | ⟨some o,h⟩ => some ⟨o,h⟩
  invFun
    | none => ⟨none,ha⟩
    | some o => ⟨some o.val,o.property⟩
  left_inv := by rintro (⟨_|o,h⟩) <;> rfl
  right_inv := by rintro (_|⟨o,h⟩) <;> rfl

def unchanged (ha : ¬G.Adj y x) :
    Anchor G x (duplicate col y) ≃ Anchor G x col where
  toFun
    | ⟨none,h⟩ => (ha h).elim
    | ⟨some o,h⟩ => ⟨o,h⟩
  invFun o := ⟨some o.val,o.property⟩
  left_inv := by
    rintro ⟨_|o,h⟩
    · exact (ha h).elim
    · rfl
  right_inv := by rintro ⟨o,h⟩; rfl

/-- The reading at index i uses i+1 copies of x. -/
theorem detects_edge [Fintype Ω] (hg : G.Connected) (hc : Covers x col) (hy : y ≠ x)
    {w : Ω} {n : ℕ} (hn : Fintype.card Ω < n) (u v : ℕ → ℕ)
    (hu : ∀ i < n, u i = axis G x col w i)
    (hv : ∀ i < n, v i = axis G x (duplicate col y) (some w) i) :
    score n v = score n u + 1 ↔ G.Adj x y := by
  rw [recover_degree hg hc hn.le hu,
    recover_degree hg (more_cover x col hc hy) (by rw [Fintype.card_option]; exact hn) hv]
  by_cases ha : G.Adj y x
  · rw [Fintype.card_congr (extra (col := col) ha), Fintype.card_option]
    exact iff_of_true rfl ha.symm
  · rw [Fintype.card_congr (unchanged (col := col) ha)]
    exact iff_of_false (by omega) (fun e => ha e.symm)

abbrev Rest (x : V) := {y : V // y ≠ x}

theorem standard_cover (x : V) : Covers x (Subtype.val : Rest x → V) where
  avoids o := o.property
  onto v hv := ⟨⟨v,hv⟩,rfl⟩

variable [Fintype V]

theorem graph_from_counts {H : SimpleGraph V} (hg : G.Connected) (hh : H.Connected)
    (h : ∀ x y : V, y ≠ x → ∃ w : Rest x, w.val ≠ y ∧
      (∀ i < Fintype.card V,
        axis G x Subtype.val w i = axis H x Subtype.val w i) ∧
      (∀ i < Fintype.card V,
        axis G x (duplicate Subtype.val y) (some w) i =
        axis H x (duplicate Subtype.val y) (some w) i)) :
    G = H := by
  ext x y
  by_cases he : y = x
  · subst y; simp
  obtain ⟨w,_,hu,hv⟩ := h x y he
  have hw : Fintype.card (Rest x) < Fintype.card V :=
    Fintype.card_subtype_lt (p := fun y => y ≠ x) (x := x) (by simp)
  have gg := detects_edge hg (standard_cover x) he (w := w) hw
    (axis G x Subtype.val w) (axis G x (duplicate Subtype.val y) (some w))
    (fun _ _ => rfl) (fun _ _ => rfl)
  exact gg.symm.trans (detects_edge hh (standard_cover x) he hw _ _ hu hv)

end Reconstruction

end CommutingLeaves

end
end CommutingLifts
