module
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Algebra.Module.Projective
public import Mathlib.Tactic.Abel

/-!
# Separated matrix relations and the mixed syzygy space
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace CutWalls

open Finset
open scoped Classical

namespace Split

open TensorProduct

variable {K U X V Y : Type*} [Field K]
    [AddCommGroup U] [AddCommGroup X] [AddCommGroup V] [AddCommGroup Y]
    [Module K U] [Module K X] [Module K V] [Module K Y]

theorem retraction (f : U →ₗ[K] X) :
    ∃ s : X →ₗ[K] U, ∀ u, f (s (f u)) = f u := by
  obtain ⟨i, hi⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨s, hs⟩ := i.exists_extend
  refine ⟨s, fun u => ?_⟩
  have h : s (f u) = i (f.rangeRestrict u) :=
    LinearMap.congr_fun hs (f.rangeRestrict u)
  rw [h]
  exact congrArg Subtype.val (LinearMap.congr_fun hi (f.rangeRestrict u))

abbrev Marks (K U X V Y : Type*) [Field K]
    [AddCommGroup U] [AddCommGroup X] [AddCommGroup V] [AddCommGroup Y]
    [Module K U] [Module K X] [Module K V] [Module K Y] :=
  (U ⊗[K] Y) × (X ⊗[K] V)

def left (Y : Type*) [AddCommGroup Y] [Module K Y] (f : U →ₗ[K] X) :
    U ⊗[K] Y →ₗ[K] X ⊗[K] Y :=
  TensorProduct.map f LinearMap.id

def right (X : Type*) [AddCommGroup X] [Module K X] (g : V →ₗ[K] Y) :
    X ⊗[K] V →ₗ[K] X ⊗[K] Y :=
  TensorProduct.map LinearMap.id g

variable (f : U →ₗ[K] X) (g : V →ₗ[K] Y) (H : Submodule K (Marks K U X V Y))

def relation : Marks K U X V Y →ₗ[K] X ⊗[K] Y :=
  LinearMap.coprod (left Y f) (right X g)

theorem single_left
    (h : ∀ u, f u = 0 → ∀ y, (u ⊗ₜ[K] y, 0) ∈ H)
    (z : U ⊗[K] Y) (hz : left Y f z = 0) : (z, 0) ∈ H := by
  obtain ⟨s, hs⟩ := retraction f
  suffices h' : (z - left Y s (left Y f z), 0) ∈ H by simpa [hz] using h'
  clear hz
  induction z using TensorProduct.inductionOn with
  | tmul x y =>
    simp only [left, map_tmul, LinearMap.id_apply, ← sub_tmul]
    exact h _ (by rw [map_sub, hs, sub_self]) y
  | add u v hu hv =>
    rw [map_add, map_add, add_sub_add_comm]
    simpa using H.add_mem hu hv

theorem single_right
    (h : ∀ v, g v = 0 → ∀ x, (0, x ⊗ₜ[K] v) ∈ H)
    (z : X ⊗[K] V) (hz : right X g z = 0) : (0, z) ∈ H := by
  obtain ⟨s, hs⟩ := retraction g
  suffices h' : (0, z - right X s (right X g z)) ∈ H by simpa [hz] using h'
  clear hz
  induction z using TensorProduct.inductionOn with
  | tmul x y =>
    simp only [right, map_tmul, LinearMap.id_apply, ← tmul_sub]
    exact h _ (by rw [map_sub, hs, sub_self]) x
  | add u v hu hv =>
    rw [map_add, map_add, add_sub_add_comm]
    simpa using H.add_mem hu hv

theorem commute (i : X →ₗ[K] U) (v : X ⊗[K] V) :
    left Y i (right X g v) = right U g (left V i v) := by
  induction v using TensorProduct.inductionOn with
  | tmul x y => simp [left, right]
  | add u v hu hv => simp only [map_add, hu, hv]

theorem mixed (W : Submodule K (X ⊗[K] Y)) (hw : ∀ u v, f u ⊗ₜ[K] g v ∈ W)
    (x : U ⊗[K] Y) (y : X ⊗[K] V) (h : left Y f x + right X g y = 0) :
    left Y f x ∈ W := by
  obtain ⟨s, hs⟩ := retraction f
  have span (w : U ⊗[K] V) : left Y f (right U g w) ∈ W := by
    induction w using TensorProduct.inductionOn with
    | tmul u v => simpa [left, right] using hw u v
    | add u v hu hv => simpa only [map_add] using W.add_mem hu hv
  have fix (w : U ⊗[K] Y) : left Y f (left Y s (left Y f w)) = left Y f w := by
    induction w using TensorProduct.inductionOn with
    | tmul u v => simp [left, hs]
    | add u v hu hv => simp only [map_add, hu, hv]
  rw [← fix x, eq_neg_of_add_eq_zero_left h, map_neg, map_neg, commute g s]
  exact W.neg_mem (span _)

def firstImage : Submodule K (X ⊗[K] Y) :=
  H.map ((left Y f).comp (LinearMap.fst K _ _))

/-- Full lifting from single syzygies and the image of the first component. -/
theorem cover
    (hzero : H ≤ LinearMap.ker (relation f g))
    (hl : ∀ u, f u = 0 → ∀ y, (u ⊗ₜ[K] y, 0) ∈ H)
    (hr : ∀ v, g v = 0 → ∀ x, (0, x ⊗ₜ[K] v) ∈ H)
    (hmix : ∀ u v, f u ⊗ₜ[K] g v ∈ firstImage f H) :
    H = LinearMap.ker (relation f g) := by
  apply le_antisymm hzero
  rintro ⟨x, y⟩ h
  change left Y f x + right X g y = 0 at h
  obtain ⟨⟨u, v⟩, huv, eq⟩ := mixed f g _ hmix x y h
  change left Y f u = left Y f x at eq
  have hv : left Y f u + right X g v = 0 := hzero huv
  have hx : left Y f (x - u) = 0 := by rw [map_sub, eq, sub_self]
  have hy : right X g (y - v) = 0 := by
    rw [map_sub, eq_neg_of_add_eq_zero_right h, eq_neg_of_add_eq_zero_right hv, eq, sub_self]
  have a := H.add_mem (single_left f H hl _ hx) (single_right g H hr _ hy)
  have b : (x, y) - (u, v) ∈ H := by simpa using a
  simpa using H.add_mem b huv

end Split

end CutWalls

end
end CommutingLifts
