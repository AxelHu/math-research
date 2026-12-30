module
public import CommutingLifts.CollisionsLabelSelect

/-!
# Full subtuple reconstruction and divided comparison for any labelling
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Collisions

open Cumulants Cumulants.Stock Cumulants.Restrictions
open Equiv Matrix Module Finset
open scoped Classical

universe u


namespace Labelled
open Split Regular Motion Bridge

variable {I : Type u} [LinearOrder I] [Fintype I] (A B D : Labelled I)
    {s n t m : ℕ} {K L : Type*} [Field K] [LinearOrder L] [Fintype L]

attribute [local instance high] regionEq


open Cumulants.Blocks Cumulative
variable (p : I → Prop)


omit [Fintype I] [LinearOrder I] in
theorem identity_labels (F : A.Identification B K) (σ : Perm A.V) :
    F.mat * action K ((Equiv.refl A.V).permCongr σ) = action K (F.e.permCongr σ) * F.mat := by
  rw [show (Equiv.refl A.V).permCongr σ = σ by ext; rfl,F.action_eq]

/-- The entire input consists of labelled polynomial equalities and the
ungraded multiplicity test on one tuple. The matching of the labels is
not required to preserve either tuple order. -/
theorem reconstruct (hs : SameSingles A B) (hp : SamePairs A B) (hm : ∀ d, B.Simple d)
    (m : ℕ) : A.base.llt (A.active p) m = B.base.llt (B.active p) m := by
  have he := A.selected_singles B p hs
  have ht := B.selected_simple p hm
  obtain ⟨F⟩ := identify _ _ (K := ℚ) he
  have hh (d : Edge (Subtype p)) (l : ℕ) :
      (A.select p).pairValue d l = (B.select p).pairValue d l := by
    rw [selected_pair,selected_pair,hp]
  let c := fun _ : Subtype p => (none : Clr 0)
  have hf := F.move he ht (fun d => order_of_eq _ _ d (hh d))
  have hb := F.unchanged he ht c ⊤ (fun d _ => order_of_eq _ _ d (fun l => (hh d l).symm))
  rw [← selected_total,← selected_total]
  exact (hf.all c ⊤).equal (Equiv.refl _) F.e (identity_labels _ _ F) F.inv F.rev hb m

theorem comparison (hs : SameSingles A B) (hm : ∀ d, B.Simple d) (hp : ∀ d, A.Order B d)
    (m : ℕ) :
    Difference (Fintype.card (A.grid.Region (A.active p))) 1
      (A.base.llt (A.active p) m) (B.base.llt (B.active p) m) := by
  have he := A.selected_singles B p hs
  obtain ⟨F⟩ := identify _ _ (K := ℚ) he
  have hf := F.move he (B.selected_simple p hm) (A.selected_order B p hp)
  let c := fun _ : Subtype p => (none : Clr 0)
  rw [← selected_total,← selected_total]
  exact (hf.all c ⊤).compare (Equiv.refl _) F.e (identity_labels _ _ F)
    F.inv F.rev F.iso.inv m

theorem rectangles (hs : SameSingles A B) (hp : SamePairs A B) (hr : Rect.Rectangular B.grid)
    (m : ℕ) : A.base.llt (A.active p) m = B.base.llt (B.active p) m :=
  A.reconstruct B p hs hp (B.rectangular hr) m

end Labelled

end Collisions

end
end CommutingLifts
