module
public import CommutingLifts.CumulantsCubeClasses

/-!
# Contracting any invertible direction of a commuting cube
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Collisions

open Cumulants Cumulants.Cube Cumulants.Cube.Vertex Cumulants.Cube.Box
open scoped Classical

namespace Staircase

variable {K : Type*} [CommRing K] {n s : ℕ} {X Y : Box K n}


def Acyclic (X : Box K n) :=
  ∀ x : X.All, X.diff x = 0 → ∃ y, X.diff y = x

def Invertible (X : Box K n) (i : Fin n) :=
  ∀ ⦃u v : Vertex n⦄ (e : Edge i u v), Function.Bijective (X.edge e)

/-- A cube is contractible in any one invertible direction. -/
theorem acyclic_of_direction (hs : X.Commutes) (i : Fin n) (hi : Invertible X i) :
    Acyclic X := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    intro x hx
    have ha : (X.side false).diff (X.part false x) = 0 := by rw [← bottom,hx,map_zero]
    have hb : pointwise X.bridge (X.part false x) = (X.side true).diff (X.part true x) := by
      rw [← sub_eq_zero,← top,hx,map_zero]
    cases i using Fin.cases with
    | zero =>
      obtain ⟨a,ea⟩ := point_surj (f := X.bridge) (fun u => (hi (.head u)).2) (X.part true x)
      refine ⟨X.pair a 0,X.parts ?_ ?_⟩
      · rw [bottom,part_pair_false]
        apply point_inj (f := X.bridge) (fun u => (hi (.head u)).1)
        rw [← natural (X.bridge_compatible hs),ea,hb]
      · rw [top,part_pair_false,part_pair_true,map_zero,sub_zero,ea]
    | succ i =>
      have h (b : Bool) : Invertible (X.side b) i := fun _ _ e => hi (.later b e)
      obtain ⟨a,ea⟩ := ih (side_commutes hs false) i (h false) _ ha
      have he : (X.side true).diff (pointwise X.bridge a - X.part true x) = 0 := by
        rw [map_sub,natural (X.bridge_compatible hs),ea,hb,sub_self]
      obtain ⟨b,eb⟩ := ih (side_commutes hs true) i (h true) _ he
      refine ⟨X.pair a b,X.parts ?_ ?_⟩
      · rw [bottom,part_pair_false,ea]
      · rw [top,part_pair_false,part_pair_true,eb,sub_sub_cancel]

theorem above {p : ℕ} (hp : n < p) (x : X.All) (h : X.proj p x = x) : x = 0 := by
  funext i
  have := bound i
  exact (fixed_iff _ _).mp h i (by omega)

def ExactAboveZero (X : Box K n) :=
  ∀ p : ℕ, 0 < p → ∀ x : X.All, X.proj p x = x → X.diff x = 0 → ∃ y, X.diff y = x

end Staircase

end Collisions

end
end CommutingLifts
