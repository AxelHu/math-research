module
public import CommutingLifts.CollisionsTensor

/-!
# One-site contractions of a tensor product of operators
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Collisions

open Cumulants Cumulants.Stock Cumulants.Restrictions
open Equiv Matrix Module Finset
open scoped Classical

universe u
namespace Motion
open Split Regular

variable {V W T : Type u} {C H K L : Type*} [Field K] [LinearOrder V] [LinearOrder W]
    [Fintype V] [Fintype W] [LinearOrder L] [Fintype L]
    [LinearOrder T] [Fintype T] [LinearOrder C] [Fintype C] [LinearOrder H] [Fintype H]
    {g : Grid V C T} {h : Grid W H T}

attribute [local instance high] regionEq


def offsite (g : Grid V C T) {i j : T} (h : j ≠ i)
    (x : Word (g.Region (Outside (site i))) L) : Word (Box g j) L :=
  word fun v => raw x ⟨v.val,fun hv => h ((show g.tag v.val = j from v.property).symm.trans hv)⟩

omit [Fintype C] [Fintype V] [Fintype L] [Fintype T] [LinearOrder L] in
theorem cut_offsite (g : Grid V C T) {i j : T} (h : j ≠ i)
    (x : Word (g.Region (Outside (site i))) L) (a : Word (Box g i) L) :
    cut g (site j) (paste g (site i) a x) = offsite g h x := by
  apply Subtype.ext
  apply congrArg toLex
  funext v
  exact combine_out (side g (site i)) (raw a) (raw x)
    ⟨v.val,fun hv => h ((show g.tag v.val = j from v.property).symm.trans hv)⟩

def other (M : Family g h K) (i : T) (y : Word (h.Region (Outside (site i))) L)
    (x : Word (g.Region (Outside (site i))) L) : K :=
  ∏ j ∈ univ.erase i, if t : j ≠ i then
    (M j).onWords L (offsite h t y) (offsite g t x) else 1

omit [Fintype C] [Fintype H] [Fintype W] in
theorem split_cell (M : Family g h K) (i : T) (y : Word (h.Region (Outside (site i))) L)
    (x : Word (g.Region (Outside (site i))) L) (b : Word (Box h i) L) (a : Word (Box g i) L) :
    (assemble M).onWords L (paste h (site i) b y) (paste g (site i) a x) =
      other M i y x * (M i).onWords L b a := by
  rw [cell,← prod_erase_mul _ _ (mem_univ i),cut_paste,cut_paste]
  congr 1
  apply prod_congr rfl
  intro j hj
  have he := (mem_erase.mp hj).1
  rw [dite_eq_left he,cut_offsite h he,cut_offsite g he]

def decompose (g : Grid V C T) (p : T → Prop) (L : Type*) :
    Word V L ≃ Word (g.Region (Outside p)) L × Word (g.Region p) L where
  toFun w := (cut g (Outside p) w, cut g p w)
  invFun y := paste g p y.2 y.1
  left_inv := paste_cut g p
  right_inv _ := Prod.ext (cut_other _ _ _ _) (cut_paste _ _ _ _)

omit [Fintype C] [Fintype H] [Fintype W] in
theorem sections (M : Family g h K) (i : T) (y : Word (h.Region (Outside (site i))) L)
    (v : Word V L → K) :
    sectionAt h (site i) y ((assemble M).onWords L *ᵥ v) =
      ∑ x, other M i y x • ((M i).onWords L *ᵥ sectionAt g (site i) x v) := by
  funext b
  change (∑ a, (assemble M).onWords L (paste h (site i) b y) a * v a) = _
  rw [← Equiv.sum_comp (decompose g (site i) L).symm,Fintype.sum_prod_type,Finset.sum_apply]
  apply sum_congr rfl
  intro x _
  rw [Pi.smul_apply,smul_eq_mul,mulVec,dotProduct,Finset.mul_sum]
  apply sum_congr rfl
  intro a _
  change (assemble M).onWords L _ (paste g (site i) a x) * v _ = _
  rw [split_cell,mul_assoc]
  rfl

end Motion

end Collisions

end
end CommutingLifts
