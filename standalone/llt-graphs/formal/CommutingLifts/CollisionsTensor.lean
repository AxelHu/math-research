module
public import CommutingLifts.CollisionsAssemble

/-!
# Factorization on point masses and inverse identities for assembled maps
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


omit [Fintype C] [Fintype V] [Fintype T] [Fintype L] [LinearOrder L] in
theorem sites_determine {x y : Word V L} (h : ∀ i, cut g (site i) x = cut g (site i) y) :
    x = y := by
  apply Subtype.ext
  apply congrArg toLex
  funext v
  exact congrArg (fun w => raw w ⟨v,rfl⟩) (h (g.tag v))

omit [Fintype C] [Fintype L] in
theorem delta_tensor (g : Grid V C T) (x : Word V L) :
    (Pi.single x 1 : Word V L → K) =
      tensor g (fun i => Pi.single (cut g (site i) x) 1) := by
  funext y
  by_cases h : y = x
  · subst y
    simp [tensor]
  rw [Pi.single_eq_of_ne h,tensor]
  obtain ⟨j,hj⟩ := not_forall.mp (mt (sites_determine (g := g)) h)
  symm
  apply prod_eq_zero (mem_univ j)
  exact Pi.single_eq_of_ne hj _

omit [Fintype C] [Fintype H] [Fintype W] in
theorem cell (M : Family g h K) (y : Word W L) (x : Word V L) :
    (assemble M).onWords L y x =
      ∏ i, (M i).onWords L (cut h (site i) y) (cut g (site i) x) := by
  have hcol := congrFun (on_tensors M
    (fun i => Pi.single (cut g (site i) x) 1)) y
  rw [← delta_tensor,tensor,mulVec_single_one] at hcol
  simp only [Matrix.mulVec_single_one] at hcol
  exact hcol

omit [Fintype C] [Fintype H] in
theorem inverse (M : Family g h K) (N : Family h g K)
    (h : ∀ (i : T) (x : Word (Box g i) L → K),
      (N i).onWords L *ᵥ ((M i).onWords L *ᵥ x) = x) :
    ∀ x : Word V L → K, (assemble N).onWords L *ᵥ ((assemble M).onWords L *ᵥ x) = x := by
  have he : (assemble N).onWords L * (assemble M).onWords L = 1 := by
    apply Matrix.ext_of_mulVec_single
    intro x
    rw [← Matrix.mulVec_mulVec,Matrix.one_mulVec,delta_tensor g,on_tensors,on_tensors]
    simp_rw [h]
  intro x
  rw [Matrix.mulVec_mulVec,he,Matrix.one_mulVec]

end Motion

end Collisions

end
end CommutingLifts
