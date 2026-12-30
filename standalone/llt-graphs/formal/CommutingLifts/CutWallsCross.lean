module
public import CommutingLifts.CutWallsLift
public import Mathlib.Algebra.Group.End

/-!
# Cross marks, simultaneous substitution and cancellation against one internal mark
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace CutWalls

open Finset
open scoped Classical

namespace Cross
variable {M N : Type*} [AddCommGroup M] [AddCommGroup N]

/-- Recursive evaluation of ∑ T^a S^(r-1-a), starting with the empty sum. -/
def delta (T S : M →+ M) (w : M) : ℕ → M
  | 0 => 0
  | r + 1 => S^[r] w + T (delta T S w r)

theorem natural (T S : M →+ M) (T' S' : N →+ N) (a : M →+ N)
    (ht : Function.Semiconj a T T') (hs : Function.Semiconj a S S')
    (w : M) (r : ℕ) :
    a (delta T S w r) = delta T' S' (a w) r := by
  induction r with
  | zero => simp [delta]
  | succ n ih => rw [delta, delta, map_add, (hs.iterate_right n) w, ht _, ih]

theorem difference (T S : M →+ M) (h : Function.Commute S T) (w : M) (r : ℕ) :
    S (delta T S w r) - T (delta T S w r) = S^[r] w - T^[r] w := by
  induction r with
  | zero => simp [delta]
  | succ n ih =>
    rw [delta, map_add, map_add, h _, add_sub_add_comm, ← map_sub, ih, map_sub,
      Function.iterate_succ_apply', Function.iterate_succ_apply']
    abel

open LinearMap TensorProduct Split
variable {K U X V Y P : Type*} [Field K]
    [AddCommGroup U] [AddCommGroup X] [AddCommGroup V] [AddCommGroup Y]
    [AddCommGroup P] [Module K U] [Module K X] [Module K V] [Module K Y]
    [Module K P] [Module K M] [Module K N]

/-- A cross term shares its substitution with a right mark.
Their difference has the required first component. -/
theorem cancel (f : U →ₗ[K] X) (a : M →ₗ[K] P) (d : M →ₗ[K] Marks K U X V Y)
    (x y : M) (ha : a x = a y) (hy : (d y).1 = 0) :
    left Y f (d x).1 ∈ firstImage f ((ker a).map d) := by
  refine ⟨d (x - y), ⟨x - y, ?_, rfl⟩, ?_⟩
  · change a (x - y) = 0
    rw [map_sub, ha, sub_self]
  · change left Y f (d (x - y)).1 = _
    rw [map_sub, Prod.fst_sub, hy, sub_zero]

/-- The right marked witness can be chosen by applying Δ to its ordinary lift. -/
theorem off_diagonal (f : U →ₗ[K] X) (a : M →ₗ[K] P)
    (d : M →ₗ[K] Marks K U X V Y) (R : N →ₗ[K] M) (p : N →ₗ[K] P)
    (T S : N →+ N) (T' S' : P →+ P)
    (ht : Function.Semiconj p T T') (hs : Function.Semiconj p S S')
    (hi : ∀ v, a (R v) = p v) (hz : ∀ v, (d (R v)).1 = 0)
    (x : M) (v : N) (r : ℕ) (hx : a x = delta T' S' (p v) r) :
    left Y f (d x).1 ∈ firstImage f ((ker a).map d) := by
  apply cancel f a d x (R (delta T S v r)) _ (hz _)
  rw [hx, hi]
  exact (natural T S T' S' p.toAddMonoidHom ht hs v r).symm

end Cross

end CutWalls

end
end CommutingLifts
