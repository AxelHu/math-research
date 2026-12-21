import CircleLists.Ordered.Tangent

/-! The ordered comparison at a single angle does not require a finite direction set. -/

noncomputable section
open Finset Matrix
open scoped Classical ComplexConjugate ComplexOrder MatrixOrder

namespace CircleLists.Ordered

open MeasureTheory

namespace Average

variable {Z W C : Type*}

def freeze (w : W) (P : Mask Z W C) : Mask Z Unit C where
  cell := P.cell
  val := fun c _ => P.val c w
  contract := fun c _ => P.contract c w

theorem freeze_nested (w : W) {L : List (Mask Z W C)} (h : nested L) :
    nested (L.map (freeze w)) := by
  apply List.pairwise_map.mpr
  exact h

theorem freeze_full (w : W) (L : List (Mask Z W C)) (z : Z) :
    full (L.map (freeze w)) z () = full L z w := by
  rw [full,full,List.map_map]
  rfl

theorem freeze_separate (w : W) (L : List (Mask Z W C)) (z y : Z) :
    separate (L.map (freeze w)) z y = (separate L z y).map (freeze w) := by
  rw [separate,separate,List.filter_map]
  rfl

theorem freeze_surviving (w : W) (L : List (Mask Z W C)) (z y : Z) :
    surviving (L.map (freeze w)) z y () = surviving L z y w := by
  rw [surviving,freeze_separate,freeze_full,freeze_full,surviving]

variable (f : Z → W → ℂ) (L : List (Mask Z W C)) (w : W)

def vector (z : Z) := f z w * full L z w

def pair := Matrix.of fun z y => f z w * conj (f y w) * surviving L z y w

theorem pointwise [Fintype Z] (h : nested L) :
    square (vector f L w) ≤ pair f L w := by
  let T : Matrix Z Unit ℂ := Matrix.of (fun z _ => f z w)
  have hg : square (vector f L w) = gram (masked T (L.map (freeze w))) := by
    ext z y
    simp [square,vecMulVec_apply,vector,gram_apply,masked_apply,freeze_full,T]
  have hk : pair f L w = kernel T (L.map (freeze w)) := by
    ext z y
    simp [pair,kernel_apply,freeze_surviving,T]
  rw [hg,hk]
  exact diagonal_squares T (freeze_nested w h)

end Average

end CircleLists.Ordered
