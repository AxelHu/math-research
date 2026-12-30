module
public import CommutingLifts.CommutingLeavesCurrents

/-!
# Alternation in the current algebra, including the quadratic relations in characteristic two
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace CommutingLeaves

open Finset
open scoped Classical

namespace Current

open scoped TensorProduct

variable (R : Type*) [CommRing R] {A L : Type*} [CommRing A] [Algebra R A]
  [LieRing L] [LieAlgebra R L]

def self (x : L) : Adjoint R L := ⟨ordered R x x, lie_self x⟩

def sym (x y : L) : Adjoint R L :=
  ⟨ordered R x y + ordered R y x, by
    rw [LinearMap.mem_ker, map_add, beta_apply, beta_apply, ← lie_skew x y, neg_add_cancel]⟩

theorem polar (x y : L) : self R (x+y) = self R x + self R y + sym R x y := by
  apply Subtype.ext
  change ordered R (x+y) (x+y) =
    ordered R x x + ordered R y y + (ordered R x y + ordered R y x)
  simp only [ordered, TensorProduct.add_tmul, TensorProduct.tmul_add, map_add]
  abel

theorem sym_left (x y z : L) : sym R (x+y) z = sym R x z + sym R y z := by
  apply Subtype.ext
  change ordered R (x+y) z + ordered R z (x+y) =
    (ordered R x z + ordered R z x) + (ordered R y z + ordered R z y)
  simp only [ordered, TensorProduct.add_tmul, TensorProduct.tmul_add, map_add]
  abel

theorem sym_swap (x y : L) : sym R y x = sym R x y := by
  apply Subtype.ext
  exact add_comm (ordered R y x) (ordered R x y)

variable (L) in
def diagonals := Submodule.span R (Set.range (self R (L := L)))

theorem self_mem (x : L) : self R x ∈ diagonals R L :=
  Submodule.subset_span ⟨x,rfl⟩

theorem sym_mem (x y : L) : sym R x y ∈ diagonals R L := by
  rw [eq_sub_of_add_eq' (polar R x y).symm]
  exact (diagonals R L).sub_mem (self_mem R _) ((diagonals R L).add_mem (self_mem R _)
    (self_mem R _))

variable (A L) in
/-- On the right side we use these generators. Their two coordinates are
computed in the next two theorems. -/
def correctionSpan : Submodule R (WithCoeff R A L × P R A L) :=
  Submodule.span R {t |
    (∃ (a : A) (x : L), t = adjointEquiv R A L (self R (a ⊗ₜ[R] x))) ∨
    ∃ (a b : A) (x y : L), t = adjointEquiv R A L (sym R (a ⊗ₜ[R] x) (b ⊗ₜ[R] y))}

theorem self_formula (a : A) (x : L) :
    let u := adjointEquiv R A L (self R (a ⊗ₜ[R] x))
    (u.1.val,u.2) = ((a*a) ⊗ₜ[R] ordered R x x, differential R a a x x) := rfl

theorem polar_formula (a b : A) (x y : L) :
    let u := adjointEquiv R A L (sym R (a ⊗ₜ[R] x) (b ⊗ₜ[R] y))
    (u.1.val,u.2) = ((a*b) ⊗ₜ[R] (ordered R x y + ordered R y x),
      differential R a b x y + differential R b a y x) := by
  dsimp only
  rw [adjointEquiv_apply]
  change directedEquiv R A L (E R a b x y + E R b a y x) = _
  rw [map_add, directedEquiv_apply, directedEquiv_apply, mul_comm b a, TensorProduct.tmul_add]
  rfl

theorem cross_mem (u v : A ⊗[R] L) :
    adjointEquiv R A L (sym R u v) ∈ correctionSpan R A L := by
  induction u using TensorProduct.inductionOn with
  | add s t hs ht =>
    rw [sym_left, map_add]
    exact (correctionSpan R A L).add_mem hs ht
  | tmul a x =>
    induction v using TensorProduct.inductionOn with
    | tmul b y => exact Submodule.subset_span (.inr ⟨a,b,x,y,rfl⟩)
    | add s t hs ht =>
      rw [sym_swap R (s+t), sym_left, map_add, ← sym_swap R s, ← sym_swap R t]
      exact (correctionSpan R A L).add_mem hs ht

theorem all_corrections :
    (diagonals R (A ⊗[R] L)).map (adjointEquiv R A L).toLinearMap =
    correctionSpan R A L := by
  apply le_antisymm
  · rw [Submodule.map_le_iff_le_comap]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨v,rfl⟩
    change adjointEquiv R A L (self R v) ∈ correctionSpan R A L
    induction v using TensorProduct.inductionOn with
    | tmul a x => exact Submodule.subset_span (.inl ⟨a,x,rfl⟩)
    | add s t hs ht =>
      rw [polar, map_add, map_add]
      exact (correctionSpan R A L).add_mem ((correctionSpan R A L).add_mem hs ht)
        (cross_mem R s t)
  · refine Submodule.span_le.mpr ?_
    rintro _ (⟨a,x,rfl⟩ | ⟨a,b,x,y,rfl⟩)
    · exact ⟨_, self_mem R (a ⊗ₜ[R] x), rfl⟩
    · exact ⟨_, sym_mem R (a ⊗ₜ[R] x) (b ⊗ₜ[R] y), rfl⟩

end Current

end CommutingLeaves

end
end CommutingLifts
