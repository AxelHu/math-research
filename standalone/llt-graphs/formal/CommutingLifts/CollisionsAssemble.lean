module
public import CommutingLifts.CollisionsMatch

/-!
# A single operator assembled from all one-piece bijections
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


abbrev Box (g : Grid V C T) (i : T) := g.Region (site i)
abbrev Matching (g : Grid V C T) (h : Grid W H T) := ∀ i : T, Box g i ≃ Box h i
abbrev Family (g : Grid V C T) (h : Grid W H T) (K : Type*) :=
  ∀ i, Motion (Box g i) (Box h i) K

def glue (f : Matching g h) : V ≃ W :=
  (sigmaFiberEquiv g.tag).symm.trans ((sigmaCongrRight f).trans (sigmaFiberEquiv h.tag))

omit [Fintype V] [Fintype W] [Fintype C] [Fintype H] [Fintype T] in
theorem glue_tag (f : Matching g h) (v : V) : h.tag (glue f v) = g.tag v :=
  (f (g.tag v) ⟨v,rfl⟩).property

omit [Fintype V] [Fintype W] [Fintype C] [Fintype H] [Fintype T] in
theorem glue_site (f : Matching g h) (i : T) (v : Box g i) :
    glue f v.val = (f i v).val := by
  rcases v with ⟨v,hv⟩
  change g.tag v = i at hv
  subst i
  rfl

def inside (p : T → Prop) (e : V ≃ W) (he : ∀ i, h.tag (e i) = g.tag i) :
    g.Region p ≃ h.Region p :=
  Equiv.subtypeEquiv e (fun i => by rw [he])

def assemble (M : Family g h K) : Motion V W K where
  J := ∀ i, (M i).J
  wt j := ∏ i, (M i).wt (j i)
  slot j := glue (g := g) (h := h) (fun i => (M i).slot (j i))

def Tagged (g : Grid V C T) (h : Grid W H T) (M : Motion V W K) :=
  ∀ j : M.J, ∀ v, h.tag (M.slot j v) = g.tag v

omit [Fintype V] [Fintype W] [Fintype C] [Fintype H] in
theorem tagged (M : Family g h K) : Tagged g h (assemble M) :=
  fun j => glue_tag (g := g) (h := h) (fun i => (M i).slot (j i))

def tensor (g : Grid V C T) (f : ∀ i, Word (Box g i) L → K) (x : Word V L) : K :=
  ∏ i, f i (cut g (site i) x)

omit [Fintype W] [Fintype C] [Fintype H] [LinearOrder L] in
theorem on_tensors (M : Family g h K) (f : ∀ i, Word (Box g i) L → K) :
    (assemble M).onWords L *ᵥ tensor g f =
      tensor h (fun i => (M i).onWords L *ᵥ f i) := by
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
  exact congrArg (raw y) (glue_site (g := g) (h := h) (fun a => (M a).slot (j a)) i v)

end Motion

end Collisions

end
end CommutingLifts
