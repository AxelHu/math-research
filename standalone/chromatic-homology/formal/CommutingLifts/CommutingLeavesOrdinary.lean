module
public import CommutingLifts.CommutingLeavesAlternating

/-!
# Identifying the quotient with the actual second homology
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace CommutingLeaves

open Finset
open scoped Classical

namespace Current

open scoped TensorProduct

variable (R : Type*) [CommRing R] {L : Type*} [LieRing L] [LieAlgebra R L]

variable (L) in
def jacobiRel : Submodule R (L ⊗[R] L) :=
  Submodule.span R {t | (∃ x : L, t = x ⊗ₜ[R] x) ∨ ∃ x y z : L,
    t = ⁅x,y⁆ ⊗ₜ[R] z + ⁅y,z⁆ ⊗ₜ[R] x + ⁅z,x⁆ ⊗ₜ[R] y}

abbrev Q (L : Type*) [LieRing L] [LieAlgebra R L] := (L ⊗[R] L) ⧸ jacobiRel R L

def wedge (x y : L) : Q R L := (jacobiRel R L).mkQ (x ⊗ₜ[R] y)

theorem wedge_self (x : L) : wedge R x x = 0 := by
  rw [wedge, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span (.inl ⟨x,rfl⟩)

theorem wedge_skew (x y : L) : wedge R y x = -wedge R x y := by
  have h := wedge_self R (x+y)
  simp only [wedge, TensorProduct.add_tmul, TensorProduct.tmul_add, map_add] at h
  change wedge R x x + wedge R y x + (wedge R x y + wedge R y y) = 0 at h
  rw [wedge_self, wedge_self, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

theorem wedge_jacobi (x y z : L) :
    wedge R ⁅x,y⁆ z + wedge R ⁅y,z⁆ x + wedge R ⁅z,x⁆ y = 0 := by
  unfold wedge
  rw [← map_add, ← map_add, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span (.inr ⟨x,y,z,rfl⟩)

variable (L) in
def projectD : D R L →ₗ[R] Q R L :=
  factorD R (jacobiRel R L).mkQ (by
    intro x y z
    change wedge R ⁅x,y⁆ z - wedge R ⁅x,z⁆ y - wedge R x ⁅y,z⁆ = 0
    have h := wedge_jacobi R x y z
    rw [wedge_skew R x ⁅y,z⁆, ← lie_skew z x] at h
    have e : wedge R (-⁅x,z⁆) y = -wedge R ⁅x,z⁆ y := by
      rw [wedge, TensorProduct.neg_tmul, map_neg, wedge]
    rw [e, ← sub_eq_add_neg, ← sub_eq_add_neg] at h
    rw [sub_right_comm, h])

@[simp] theorem projectD_ordered (x y : L) : projectD R L (ordered R x y) = wedge R x y := rfl

variable (L) in
def wedgeBeta : Q R L →ₗ[R] L :=
  (jacobiRel R L).liftQ (LieModule.toModuleHom R L L) (by
    refine Submodule.span_le.mpr ?_
    rintro _ (⟨x,rfl⟩ | ⟨x,y,z,rfl⟩)
    · exact lie_self x
    · change LieModule.toModuleHom R L L (_ + _ + _) = 0
      rw [map_add, map_add]
      change ⁅⁅x,y⁆,z⁆ + ⁅⁅y,z⁆,x⁆ + ⁅⁅z,x⁆,y⁆ = 0
      rw [← lie_skew ⁅y,z⁆ x, leibniz_lie, ← lie_skew ⁅z,x⁆ y, ← lie_skew z x,
        lie_neg]
      abel)

theorem projectD_beta (d : D R L) : wedgeBeta R L (projectD R L d) = beta R L d := by
  obtain ⟨v,rfl⟩ := (rel R L).mkQ_surjective d
  induction v using TensorProduct.inductionOn with
  | tmul x y => rfl
  | add s t hs ht => rw [map_add, map_add, map_add, map_add, hs, ht]

variable (L) in
abbrev Second := LinearMap.ker (wedgeBeta R L)

variable (L) in
def toSecond : Adjoint R L →ₗ[R] Second R L :=
  ((projectD R L).comp (Adjoint R L).subtype).codRestrict _ fun d =>
    (projectD_beta R d.val).trans d.property

theorem ontoSecond : Function.Surjective (toSecond R L) := by
  intro c
  obtain ⟨v,hv⟩ := (jacobiRel R L).mkQ_surjective c.val
  let d := (rel R L).mkQ v
  have e : projectD R L d = c.val := hv
  have h : d ∈ Adjoint R L := by
    rw [LinearMap.mem_ker, ← projectD_beta, e]
    exact c.property
  exact ⟨⟨d,h⟩,Subtype.ext e⟩

theorem jacobi_le :
    jacobiRel R L ≤ ((diagonals R L).map (Adjoint R L).subtype).comap (rel R L).mkQ := by
  refine Submodule.span_le.mpr ?_
  rintro _ (⟨x,rfl⟩ | ⟨x,y,z,rfl⟩)
  · exact ⟨self R x, self_mem R x, rfl⟩
  · refine ⟨sym R x ⁅y,z⁆, sym_mem R x ⁅y,z⁆, ?_⟩
    rw [map_add, map_add]
    change ordered R x ⁅y,z⁆ + ordered R ⁅y,z⁆ x =
      ordered R ⁅x,y⁆ z + ordered R ⁅y,z⁆ x + ordered R ⁅z,x⁆ y
    have e : ordered R ⁅z,x⁆ y = -ordered R ⁅x,z⁆ y := by
      rw [← lie_skew z x, ordered, TensorProduct.neg_tmul, map_neg, ordered]
    rw [e, ← sub_eq_zero.mp (jac R x y z)]
    abel

theorem ker_toSecond : LinearMap.ker (toSecond R L) = diagonals R L := by
  apply le_antisymm
  · intro u hu
    have q : projectD R L u.val = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hu)
    obtain ⟨v,hv⟩ := (rel R L).mkQ_surjective u.val
    rw [← hv] at q
    change (jacobiRel R L).mkQ v = 0 at q
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at q
    obtain ⟨t,ht,he⟩ := jacobi_le R q
    have e : t = u := Subtype.ext (he.trans hv)
    exact e ▸ ht
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨x,rfl⟩
    exact Subtype.ext (wedge_self R x)

variable {A : Type*} [CommRing A] [Algebra R A]

variable (A L) in
def realize : WithCoeff R A L × P R A L →ₗ[R] Second R (A ⊗[R] L) :=
  (toSecond R (A ⊗[R] L)).comp (adjointEquiv R A L).symm.toLinearMap

/-- Ordinary second homology is presented by the two summands with precisely
the square and polarized relations of self_formula and polar_formula. -/
theorem current_presentation :
    Function.Surjective (realize R L A) ∧ LinearMap.ker (realize R L A) = correctionSpan R A L := by
  constructor
  · exact (ontoSecond R).comp (adjointEquiv R A L).symm.surjective
  · rw [← all_corrections, ← ker_toSecond]
    ext y
    constructor
    · intro hy
      exact ⟨(adjointEquiv R A L).symm y, hy, (adjointEquiv R A L).apply_symm_apply y⟩
    · rintro ⟨x,hx,rfl⟩
      change toSecond R _ ((adjointEquiv R A L).symm (adjointEquiv R A L x)) = 0
      rw [LinearEquiv.symm_apply_apply]
      exact hx

end Current

end CommutingLeaves

end
end CommutingLifts
