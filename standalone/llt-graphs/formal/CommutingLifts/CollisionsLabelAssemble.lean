module
public import CommutingLifts.CollisionsLabelBlocks

/-!
# Assembling matched one-piece bijections without preserving the order on diagrams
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


abbrev Family (K : Type*) := ∀ i, Motion (A.Bin i) (B.Bin i) K
abbrev Match := ∀ i, A.Bin i ≃ B.Bin i

def boxes : ((i : I) × A.Bin i) ≃ A.V :=
  (sigmaCongrLeft (β := fun j => A.grid.Region (site j)) A.name).trans
    (sigmaFiberEquiv A.grid.tag)

variable {A B D}
def unpack (e : Match A B) : A.V ≃ B.V :=
  A.boxes.symm.trans ((sigmaCongrRight e).trans B.boxes)

omit [Fintype I] [LinearOrder I] in
theorem unpack_at (e : Match A B) (i : I) (v : A.Bin i) :
    unpack e v.val = (e i v).val := by
  change unpack e (A.boxes ⟨i,v⟩) = _
  rw [unpack,Equiv.trans_apply,Equiv.symm_apply_apply]
  rfl

omit [Fintype I] [LinearOrder I] in
theorem unpack_tag (e : Match A B) (v : A.V) :
    B.mark (unpack e v) = A.mark v := by
  obtain ⟨⟨i,w⟩,rfl⟩ := A.boxes.surjective v
  change B.mark (unpack e w.val) = A.mark w.val
  rw [unpack_at e i w,(A.site_mark _ _).mp w.property,(B.site_mark _ _).mp (e i w).property]

def Preserves (A B : Labelled I) (M : Motion A.V B.V K) :=
  ∀ j : M.J, ∀ v, B.mark (M.slot j v) = A.mark v

def assemble (M : Family A B K) : Motion A.V B.V K where
  J := ∀ i, (M i).J
  wt j := ∏ i, (M i).wt (j i)
  slot j := unpack (A := A) (B := B) (fun i => (M i).slot (j i))

theorem preserves_labels (M : Family A B K) : Preserves A B (assemble M) :=
  fun j => unpack_tag (A := A) (B := B) (fun i => (M i).slot (j i))

def tensor (A : Labelled I) (f : ∀ i, Word (A.Bin i) L → K) (x : Word A.V L) : K :=
  ∏ i, f i (cut A.grid (A.slot i) x)

omit [LinearOrder L] in
theorem pure (M : Family A B K) (f : ∀ i, Word (A.Bin i) L → K) :
    (assemble M).onWords L *ᵥ tensor A f =
      tensor B (fun i => (M i).onWords L *ᵥ f i) := by
  funext y
  rw [Motion.apply,tensor]
  simp_rw [Motion.apply]
  rw [Fintype.prod_sum]
  refine sum_congr (Alternant.univ_eq _ _) ?_
  intro j _
  rw [prod_mul_distrib]
  congr 1
  unfold tensor
  apply prod_congr rfl
  intro i _
  congr 1
  apply Subtype.ext
  apply congrArg toLex
  funext v
  exact congrArg (raw y) (unpack_at (A := A) (B := B) (fun t => (M t).slot (j t)) i v)

end Labelled

end Collisions

end
end CommutingLifts
