module
public import CommutingLifts.CollisionsStaircase

/-!
# Using separate contractions on different blocks of the same row
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Collisions

open Cumulants Cumulants.Cube Cumulants.Cube.Vertex Cumulants.Cube.Box
open scoped Classical

namespace Staircase

variable {K : Type*} [CommRing K] {n s : ℕ} {X Y : Box K n}


variable {I : Type*} {Z : I → Box K n}

theorem acyclic_product (F : ∀ i, X.Family (Z i))
    (hf : ∀ i, Compatible (F i))
    (h : Function.Bijective (fun x : X.All => fun i => pointwise (F i) x))
    (hz : ∀ i, Acyclic (Z i)) : Acyclic X := by
  intro x hx
  have ht (i : I) : (Z i).diff (pointwise (F i) x) = 0 := by rw [natural (hf i),hx,map_zero]
  choose v hv using fun i => hz i _ (ht i)
  obtain ⟨y,hy⟩ := h.2 v
  refine ⟨y,h.1 ?_⟩
  funext i
  change pointwise (F i) (X.diff y) = pointwise (F i) x
  rw [← natural (hf i),show pointwise (F i) y = v i from congrFun hy i,hv]

theorem acyclic_summand {F : X.Family Y} {G : Y.Family X}
    (hf : Compatible F) (hg : Compatible G) (h : ∀ u v, G u (F u v) = v)
    (hy : Acyclic Y) : Acyclic X := by
  intro x hx
  have hh : Y.diff (pointwise F x) = 0 := by rw [natural hf,hx,map_zero]
  obtain ⟨y,ey⟩ := hy _ hh
  exact ⟨pointwise G y,by rw [natural hg,ey]; exact funext fun i => h i (x i)⟩

/-- The resolution property on the cube and the faces obtained by
successively fixing its first coordinate. -/
def Resolved : ∀ {m : ℕ}, Box K m → Prop
  | 0, _ => True
  | _+1, B => ExactAboveZero B ∧ ∀ b, Resolved (B.side b)

end Staircase

end Collisions

end
end CommutingLifts
