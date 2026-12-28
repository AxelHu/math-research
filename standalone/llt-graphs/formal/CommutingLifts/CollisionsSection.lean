module
public import CommutingLifts.CollisionsBlockBasis
public import CommutingLifts.CollisionsInterpolate
public import CommutingLifts.CollisionsPivots

/-!
# Sections at a fixed exterior word and interpolation in cumulative degree
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Collisions

open Cumulants Cumulants.Restrictions Cumulants.ColorTable Cumulants.Blocks
open MvPolynomial Matrix Equiv Finset
open scoped Classical

namespace Split

variable {K T V C L : Type*} [LinearOrder T] [LinearOrder V] [LinearOrder C]
    [LinearOrder L] [Fintype T] [Fintype V] [Fintype C] [Fintype L]
    [Field K]
    (g : Grid V C T) {s : ℕ} (p : T → Prop)

attribute [local instance high] regionEq


open Bridge Filtered

def sectionAt (y : Word (g.Region (Outside p)) L) :
    (Word V L → K) →ₗ[K] (Word (g.Region p) L → K) where
  toFun v x := v (paste g p x y)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype T] [Fintype V] [Fintype C] [Fintype L] [LinearOrder L] in
theorem section_times (y : Word (g.Region (Outside p)) L)
    (f : Word (g.Region p) L → K) (k : Word (g.Region (Outside p)) L → K) :
    sectionAt g p y (times g p f k) = k y • f := by
  funext x
  change f (cut g p (paste g p x y)) * k (cut g (Outside p) (paste g p x y)) = k y * f x
  rw [cut_paste,cut_other,mul_comm]

variable {g} (D : g.Setting s) (π : Part s) {u : T → K}

theorem rows_unique (hc : Function.Injective D.c) (hu : RegularAt D u π)
    (n : ℕ) {v : Word V L → K} (hv : v ∈ atMost D π u L n)
    (hz : ∀ i : Index g L, weight D π i ≤ n → v i.val = 0) : v = 0 :=
  uniqueness (mat D π u L) (weight D π) Subtype.val
    (scalar_lower D (Stock.all V L) π u) (scalar_diag D _ hc hu) n hv hz

theorem rows_ext (hc : Function.Injective D.c) (hu : RegularAt D u π)
    (n : ℕ) (v : Word V L → K) :
    ∃ z ∈ atMost D π u L n, ∀ i : Index g L, weight D π i ≤ n → v i.val = z i.val :=
  fit (mat D π u L) (weight D π) Subtype.val
    (scalar_lower D (Stock.all V L) π u) (scalar_diag D _ hc hu)
    (inject_scalar D _ hc hu) n v

theorem together_col (u : T → K) (i : Index (part g p) L)
    (j : Index (part g (Outside p)) L) :
    (together p D π u L).col (i,j) = times g p
      ((mat (restrict p D) π (u ∘ Subtype.val) L).col i)
      ((mat (restrict (Outside p) D) π (u ∘ Subtype.val) L).col j) := by
  funext w
  simp only [together,crossed,Matrix.col_apply,Matrix.of_apply,times]

theorem section_mem (hc : Function.Injective D.c) (hg : Function.Surjective g.tag)
    (hp : Preserves p (Setoid.comap D.c π)) (hu : RegularAt D u π)
    (n : ℕ) {v : Word V L → K} (hv : v ∈ atMost D π u L n)
    (y : Word (g.Region (Outside p)) L) :
    sectionAt g p y v ∈ atMost (restrict p D) π (u ∘ Subtype.val) L n := by
  rw [blocks p D π hc hg hp hu] at hv
  suffices hs : low (together p D π u L) (costs p D π) n ≤
      (atMost (restrict p D) π (u ∘ Subtype.val) L n).comap (sectionAt g p y) from hs hv
  rw [low_le]
  rintro ⟨i,j⟩ hij
  let P := mat (restrict p D) π (u ∘ Subtype.val) L
  rw [Submodule.mem_comap,together_col,section_times]
  apply Submodule.smul_mem
  have hi : weight (restrict p D) π i ≤ n :=
    le_trans (Nat.le_add_right _ (weight (restrict (Outside p) D) π j)) hij
  exact low_mono P (weight (restrict p D) π) hi (low_col P _ i)

end Split

end Collisions

end
end CommutingLifts
