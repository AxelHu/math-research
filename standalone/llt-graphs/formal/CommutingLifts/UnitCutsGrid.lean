module
public import CommutingLifts.UnitCutsColors
public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Ring.Basic

/-!
# The exact intersection and sum tests on the two auxiliary strings
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace UnitCuts

open Finset
open scoped Classical

namespace Grid

/-- The top powers of t and u have coordinates (0,0). -/
abbrev Table (a c : ℕ) (M : Type*) := Fin a → Fin c → M

variable {M : Type*} [AddCommGroup M] {a c x y : ℕ} {L R : M →+ M}

def Rows (x : ℕ) (L : M →+ M) (F : Table a c M) : Prop :=
  ∀ q, ∃ w, ∀ p, F p q = L^[p.val] (L^[x] w)

def Cols (y : ℕ) (R : M →+ M) (F : Table a c M) : Prop :=
  ∀ p, ∃ w, ∀ q, F p q = R^[q.val] (R^[y] w)

def full (a c : ℕ) (L R : M →+ M) (z : M) : Table a c M :=
  fun p q => L^[p.val] (R^[q.val] z)

theorem left_full (a c x : ℕ) (h : Function.Commute L R) (v : M) :
    Rows x L (full a c L R (L^[x] v)) := by
  intro q
  refine ⟨R^[q.val] v, fun p => ?_⟩
  unfold full
  rw [(h.iterate_iterate x q.val) v]

theorem right_full (a c y : ℕ) (h : Function.Commute L R) (v : M) :
    Cols y R (full a c L R (R^[y] v)) := by
  intro p
  refine ⟨L^[p.val] v, fun q => ?_⟩
  unfold full
  rw [(h.iterate_iterate p.val q.val) (R^[y] v), (h.iterate_iterate p.val y) v]

variable [NeZero a] [NeZero c]

theorem intersection (h : Function.Commute L R) (F : Table a c M) :
    Rows x L F ∧ Cols y R F ↔ F = full a c L R (F 0 0) ∧
      (∃ v, F 0 0 = L^[x] v) ∧ (∃ w, F 0 0 = R^[y] w) := by
  constructor
  · rintro ⟨hl, hr⟩
    obtain ⟨v, hv⟩ := hl 0
    obtain ⟨w, hw⟩ := hr 0
    have a₀ : F 0 0 = L^[x] v := hv 0
    have c₀ : F 0 0 = R^[y] w := hw 0
    refine ⟨?_, ⟨v, a₀⟩, ⟨w, c₀⟩⟩
    funext p q
    obtain ⟨t, ht⟩ := hl q
    have eq : F 0 q = L^[x] t := ht 0
    rw [ht, ← eq, hw, full, c₀]
  · rintro ⟨f, ⟨v,hv⟩, w,hw⟩
    constructor
    · conv => arg 3; rw [f, hv]
      exact left_full a c x h v
    · conv => arg 3; rw [f, hw]
      exact right_full a c y h w

def InSum (x y : ℕ) (L R : M →+ M) (F : Table a c M) : Prop :=
  ∃ G H, Rows x L G ∧ Cols y R H ∧ F = G + H

theorem top (h : Function.Commute L R) (z : M) :
    InSum x y L R (full a c L R z) ↔ ∃ v w, z = L^[x] v + R^[y] w := by
  constructor
  · rintro ⟨G,H,l,r,e⟩
    obtain ⟨v,hv⟩ := l 0
    obtain ⟨w,hw⟩ := r 0
    have t := congrFun (congrFun e 0) 0
    change z = G 0 0 + H 0 0 at t
    exact ⟨v, w, t.trans (congrArg₂ (· + ·) (hv 0) (hw 0))⟩
  · rintro ⟨v,w,e⟩
    refine ⟨_,_,left_full a c x h v, right_full a c y h w, ?_⟩
    funext p q
    simp [full, e]

end Grid

end UnitCuts

end
end CommutingLifts
