module
public import CommutingLifts.CollisionsAcyclic

/-!
# Amplitude of a cube resolved in only its highest rows
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace MatroidTests

open Finset Module Cumulants
open scoped Classical

open Cube Cube.Vertex Cube.Box Collisions.Staircase


variable {K : Type*} [CommRing K] {n s h : ℕ} {X Y : Box K n}


universe u

/-- A cube of augmented column resolutions. Only the highest h rows
(ending in row s+1) have to be horizontally acyclic. -/
structure PartialLadder (X : Box K n) (s h : ℕ) where
  bound : h ≤ s
  row : ℕ → Box.{_,u} K n
  step : ∀ j, (row j).Family (row (j+1))
  finish : (row (s+1)).Family X
  sq : ∀ j, (row j).Commutes
  chain : ∀ j, Compatible (step j)
  end_map : Compatible finish
  below : ∀ j, j < s → ∀ u, Function.Exact (step j u) (step (j+1) u)
  last : ∀ u, Function.Exact (step s u) (finish u)
  onto : ∀ u, Function.Surjective (finish u)
  upper : ∀ j, j ≤ s → s < j+h → Acyclic (row (j+1))

namespace PartialLadder

variable (L : PartialLadder X s h)

theorem horizontal {j p : ℕ} (hj : j ≤ s) (hp : s+n < j+h+p)
    (x : (L.row (j+1)).All) (hx : (L.row (j+1)).proj p x = x)
    (dx : ∃ y, pointwise (L.step j) y = (L.row (j+1)).diff x) :
    ∃ w y, (L.row (j+1)).diff w + pointwise (L.step j) y = x := by
  induction j generalizing p with
  | zero =>
    have := L.bound
    exact ⟨0,0,by rw [map_zero,map_zero,zero_add (0 : (L.row 1).All),above (by omega) x hx]⟩
  | succ j ih =>
    by_cases hpn : n < p
    · exact ⟨0,0,by rw [map_zero,map_zero,zero_add,above hpn x hx]⟩
    obtain ⟨y,hy⟩ := dx
    let z := (L.row (j+1)).proj ((p : ℤ)+1) y
    have hz : pointwise (L.step (j+1)) z = (L.row (j+2)).diff x := by
      unfold z
      rw [← project_maps,hy,boundary _ _ hx]
    have hv : ∃ v, pointwise (L.step j) v = (L.row (j+1)).diff z := by
      apply (point_exact (L.below j hj) _).mp
      rw [← natural (L.chain (j+1)),hz,square_zero (L.sq _)]
    have hf : (L.row (j+1)).proj ((p+1 : ℕ) : ℤ) z = z := by
      rw [Nat.cast_add,Nat.cast_one]
      exact project_twice _ _
    obtain ⟨b,c,hbc⟩ := ih (p := p+1) (by omega) (by omega) z hf hv
    have hc : pointwise (L.step (j+1)) (pointwise (L.step j) c) = 0 :=
      (point_exact (L.below j hj) _).mpr ⟨_,rfl⟩
    have he : (L.row (j+2)).diff (x - pointwise (L.step (j+1)) b) = 0 := by
      rw [map_sub,natural (L.chain _),← hz,← hbc,map_add,hc,add_zero,sub_self]
    obtain ⟨w,hw⟩ := L.upper (j+1) hj (by omega) _ he
    exact ⟨w,b,by rw [hw,sub_add_cancel]⟩

/-- Every homogeneous cocycle above the nullity bound is a coboundary. -/
theorem exact (L : PartialLadder X s h) (p : ℕ) (hp : n < p+h)
    (x : X.All) (hx : X.proj p x = x) (dx : X.diff x = 0) :
    ∃ y, X.diff y = x := by
  obtain ⟨y,hy⟩ := point_surj L.onto x
  let z := (L.row (s+1)).proj p y
  have hz : pointwise L.finish z = x := by rw [← hx,← hy,project_maps]
  have he : ∃ v, pointwise (L.step s) v = (L.row (s+1)).diff z := by
    apply (point_exact L.last _).mp
    rw [← natural L.end_map,hz,dx]
  obtain ⟨w,u,hw⟩ := L.horizontal (p := p) le_rfl (by omega) z (project_twice _ _) he
  have hu : pointwise L.finish (pointwise (L.step s) u) = 0 :=
    (point_exact L.last _).mpr ⟨_,rfl⟩
  exact ⟨pointwise L.finish w,by rw [natural L.end_map,← hz,← hw,map_add,hu,add_zero]⟩

end PartialLadder

end MatroidTests

end
end CommutingLifts
