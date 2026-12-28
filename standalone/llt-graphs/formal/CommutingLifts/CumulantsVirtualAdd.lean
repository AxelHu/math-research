module

public import CommutingLifts.CumulantsVirtualSplit

/-!
# Additivity of both Hom dimensions for equivariant splittings
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants
namespace Virtual

open Module

variable {K G A B D Z M : Type*} [Field K] [Group G]
    [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    [AddCommGroup D] [Module K D] [AddCommGroup M] [Module K M]
    [AddCommGroup Z] [Module K Z]


variable (ρ : G →* Module.End K A) (τ : G →* Module.End K B)
    (ν : G →* Module.End K D) (ζ : G →* Module.End K Z) (μ : G →* Module.End K M)

namespace Split

variable {ρ τ} (S : Split ρ τ)

/-- The action on the residual summand is induced on the kernel. -/
def rest : G →* Module.End K S.p.ker :=
  restrict ρ S.p.ker (by
    intro g x hx
    change S.p x = 0 at hx
    change S.p (ρ g x) = 0
    rw [S.hp g,hx,map_zero])

def k : S.p.ker →ₗ[K] A := S.p.ker.subtype

def q : A →ₗ[K] S.p.ker :=
  (LinearMap.id - S.i.comp S.p).codRestrict _ (by
    intro x
    change S.p (x - S.i (S.p x)) = 0
    rw [map_sub,S.pi,sub_self])

theorem hk : S.k ∈ hom S.rest ρ := fun _ _ => rfl

theorem hq : S.q ∈ hom ρ S.rest := by
  intro g x
  apply Subtype.ext
  change ρ g x - S.i (S.p (ρ g x)) = ρ g (x - S.i (S.p x))
  rw [S.hp g,S.hi g,map_sub]

theorem pk (x : S.p.ker) : S.p (S.k x) = 0 := x.property

theorem qi (y : B) : S.q (S.i y) = 0 := by
  apply Subtype.ext
  change S.i y - S.i (S.p (S.i y)) = 0
  rw [S.pi,sub_self]

theorem qk (x : S.p.ker) : S.q (S.k x) = x := by
  apply Subtype.ext
  change S.k x - S.i (S.p (S.k x)) = S.k x
  rw [S.pk,map_zero,sub_zero]

theorem recover (x : A) : S.i (S.p x) + S.k (S.q x) = x := by
  change S.i (S.p x) + (x - S.i (S.p x)) = x
  exact add_sub_cancel _ _

/-- Restriction to the two summands in the source of a morphism. -/
def fromRep : hom ρ μ ≃ₗ[K] (hom τ μ × hom S.rest μ) where
  toFun f :=
    (⟨f.val.comp S.i, comp_mem f.property S.hi⟩, ⟨f.val.comp S.k, comp_mem f.property S.hk⟩)
  invFun h := ⟨h.1.val.comp S.p + h.2.val.comp S.q,
    (hom ρ μ).add_mem (comp_mem h.1.property S.hp) (comp_mem h.2.property S.hq)⟩
  left_inv f := by
    apply Subtype.ext
    ext x
    change f.val (S.i (S.p x)) + f.val (S.k (S.q x)) = f.val x
    rw [← map_add,S.recover]
  right_inv h := by
    apply Prod.ext
    · apply Subtype.ext
      ext y
      change h.1.val (S.p (S.i y)) + h.2.val (S.q (S.i y)) = h.1.val y
      rw [S.pi,S.qi,map_zero,add_zero]
    · apply Subtype.ext
      ext x
      change h.1.val (S.p (S.k x)) + h.2.val (S.q (S.k x)) = h.2.val x
      rw [S.pk,S.qk,map_zero,zero_add]
  map_add' f g := by ext x <;> rfl
  map_smul' c f := by ext x <;> rfl

/-- Projection to the two summands in the target of a morphism. -/
def toRep : hom μ ρ ≃ₗ[K] (hom μ τ × hom μ S.rest) where
  toFun f :=
    (⟨S.p.comp f.val, comp_mem S.hp f.property⟩, ⟨S.q.comp f.val, comp_mem S.hq f.property⟩)
  invFun h := ⟨S.i.comp h.1.val + S.k.comp h.2.val,
    (hom μ ρ).add_mem (comp_mem S.hi h.1.property) (comp_mem S.hk h.2.property)⟩
  left_inv f := by
    apply Subtype.ext
    exact LinearMap.ext fun x => S.recover (f.val x)
  right_inv h := by
    apply Prod.ext
    · apply Subtype.ext
      apply LinearMap.ext
      intro x
      change S.p (S.i (h.1.val x) + S.k (h.2.val x)) = h.1.val x
      rw [map_add,S.pi,S.pk,add_zero]
    · apply Subtype.ext
      apply LinearMap.ext
      intro x
      change S.q (S.i (h.1.val x) + S.k (h.2.val x)) = h.2.val x
      rw [map_add,S.qi,S.qk,zero_add]
  map_add' f g := by
    apply Prod.ext
    · apply Subtype.ext
      exact LinearMap.ext fun x => map_add S.p (f.val x) (g.val x)
    · apply Subtype.ext
      exact LinearMap.ext fun x => map_add S.q (f.val x) (g.val x)
  map_smul' c f := by
    apply Prod.ext
    · apply Subtype.ext
      exact LinearMap.ext fun x => map_smul S.p c (f.val x)
    · apply Subtype.ext
      exact LinearMap.ext fun x => map_smul S.q c (f.val x)

variable [FiniteDimensional K A] [FiniteDimensional K B] [FiniteDimensional K M]

theorem add_source : pairing ρ μ = pairing τ μ + pairing S.rest μ := by
  rw [pairing,(S.fromRep μ).finrank_eq,finrank_prod,Nat.cast_add]
  rfl

theorem add_target : pairing μ ρ = pairing μ τ + pairing μ S.rest := by
  have : Free K (hom μ S.rest) := Module.Free.of_divisionRing K (hom μ S.rest)
  rw [pairing,(S.toRep μ).finrank_eq,finrank_prod,Nat.cast_add]
  rfl

omit [FiniteDimensional K B] in
theorem decrease [Nontrivial B] : finrank K S.p.ker < finrank K A := by
  apply Submodule.finrank_lt
  intro e
  obtain ⟨y,hy⟩ := exists_ne (0 : B)
  have he : S.i y ∈ S.p.ker := by rw [e]; trivial
  exact hy ((S.pi y).symm.trans he)

end Split

end Virtual
end Cumulants

end
end CommutingLifts
