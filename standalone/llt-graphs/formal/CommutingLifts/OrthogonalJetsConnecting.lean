module
public import CommutingLifts.OrthogonalJetsExchange

/-!
# Two-periodic connecting diagram, cut by a parameter, and exactness on the other side
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace OrthogonalJets

open Finset
open scoped Classical

namespace Periodic

/-- We only need the two maps on a common module. -/
structure Pair (R X : Type*) [CommRing R] [AddCommGroup X] [Module R X] where
  u : X →ₗ[R] X
  v : X →ₗ[R] X
  uv : ∀ x, u (v x) = 0
  vu : ∀ x, v (u x) = 0

variable {R X Y Z : Type*} [CommRing R]
  [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
  [AddCommGroup Z] [Module R Z]

namespace Pair

def exactU (A : Pair R X) : Prop := ∀ x, A.u x = 0 → ∃ y, x = A.v y

def swap (A : Pair R X) : Pair R X := ⟨A.v, A.u, A.vu, A.uv⟩

structure Extension (A : Pair R X) (B : Pair R Y) (D : Pair R Z) where
  i : X →ₗ[R] Y
  p : Y →ₗ[R] Z
  inj : Function.Injective i
  surj : Function.Surjective p
  seq : ∀ y, p y = 0 ↔ ∃ x, i x = y
  iu : ∀ x, i (A.u x) = B.u (i x)
  iv : ∀ x, i (A.v x) = B.v (i x)
  pu : ∀ y, p (B.u y) = D.u (p y)
  pv : ∀ y, p (B.v y) = D.v (p y)

variable {A : Pair R X} {B : Pair R Y} {D : Pair R Z}

theorem Extension.zero (e : Extension A B D) (x : X) : e.p (e.i x) = 0 :=
  (e.seq _).mpr ⟨x, rfl⟩

/-- A connecting element is represented upstairs by applying the vertical
operator to a chosen lift. Exactness of the middle term exchanges the two
parities, in both directions. -/
theorem shift (e : Extension A B D) (hu : B.exactU) (hv : B.swap.exactU) :
    A.exactU ↔ D.swap.exactU := by
  change _ ↔ ∀ z, D.v z = 0 → ∃ w, z = D.u w
  change ∀ y, B.v y = 0 → ∃ b, y = B.u b at hv
  constructor
  · intro ha z hz
    obtain ⟨y, rfl⟩ := e.surj z
    obtain ⟨x, hx⟩ := (e.seq (B.v y)).mp (by rw [e.pv, hz])
    obtain ⟨w, rfl⟩ := ha x (e.inj (by rw [e.iu, hx, B.uv, map_zero]))
    obtain ⟨q, hq⟩ := hv (y - e.i w) (by rw [map_sub, ← e.iv, hx, sub_self])
    exact ⟨e.p q, by rw [← e.pu, ← hq, map_sub, e.zero, sub_zero]⟩
  · intro hd x hx
    obtain ⟨y, hy⟩ := hu (e.i x) (by rw [← e.iu, hx, map_zero])
    obtain ⟨w, hw⟩ := hd (e.p y) (by rw [← e.pv, ← hy, e.zero])
    obtain ⟨q, rfl⟩ := e.surj w
    obtain ⟨a, ha⟩ := (e.seq (y - B.u q)).mp (by rw [map_sub, e.pu, hw, sub_self])
    exact ⟨a, e.inj (by rw [e.iv, ha, map_sub, B.vu, sub_zero, ← hy])⟩

/-- Cutting by a regular parameter preserves the vanishing side if the
parameter also acts regularly on the opposite homology. -/
theorem cut (hu : A.exactU) (s : R) (hs : ∀ z : X, s • z = 0 → z = 0)
    (hreg : ∀ y : X, A.v y = 0 → (∃ w, s • y = A.u w) → ∃ w, y = A.u w)
    (x y : X) (hx : A.u x = s • y) :
    ∃ b z, x = A.v b + s • z := by
  obtain ⟨z, hz⟩ := hreg y (hs _ (by rw [← map_smul, ← hx, A.vu])) ⟨x, hx.symm⟩
  obtain ⟨b, hb⟩ := hu (x - s • z) (by rw [map_sub, map_smul, hx, hz, sub_self])
  exact ⟨b, z, by rw [← hb, sub_add_cancel]⟩

/-- Every cycle of the other parity lifts. -/
theorem lift_other (hu : A.exactU) (s : R) (hs : ∀ z : X, s • z = 0 → z = 0)
    (x y : X) (hx : A.v x = s • y) :
    ∃ z, A.v (x - s • z) = 0 := by
  obtain ⟨z, hz⟩ := hu y (hs _ (by rw [← map_smul, ← hx, A.uv]))
  exact ⟨z, by rw [map_sub, map_smul, hx, hz, sub_self]⟩

end Pair

end Periodic

end OrthogonalJets

end
end CommutingLifts
