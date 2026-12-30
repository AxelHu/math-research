module
public import CommutingLifts.TiedBlocksSaturated

/-!
# Image dimensions in the companion formula and the corner filtration
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace TiedBlocks

open scoped Classical

open Module LinearMap
open DoublePass

variable {K D G : Type*} [Field K] [AddCommGroup D] [Module K D]
    [AddCommGroup G] [Module K G]

variable {U W : Type*} [AddCommGroup U] [AddCommGroup W] [Module K U] [Module K W]

theorem two_ranks [FiniteDimensional K G] [FiniteDimensional K W]
    (f : D →ₗ[K] G) (g : D →ₗ[K] W) :
    finrank K (range (f.prod g)) = finrank K (range f) + finrank K ((ker f).map g) := by
  let P := range (f.prod g)
  let i := LinearMap.inr K G W
  have hi : Function.Injective i := fun _ _ h => congrArg Prod.snd h
  have hfst : P.map (LinearMap.fst ..) = range f := by
    unfold P
    rw [← range_comp]
    rfl
  have hrest : P ⊓ ker (LinearMap.fst K G W) = ((ker f).map g).map i := by
    ext u
    constructor
    · rintro ⟨⟨a,rfl⟩,ha⟩
      have h0 : f a = 0 := ha
      refine ⟨_,⟨a,ha,rfl⟩,Prod.ext h0.symm rfl⟩
    · rintro ⟨_,⟨a,ha,rfl⟩,rfl⟩
      exact ⟨⟨a,Prod.ext (mem_ker.mp ha) rfl⟩,rfl⟩
  have hr := rank_at P (LinearMap.fst K G W)
  rw [hfst,hrest, ← (Submodule.equivMapOfInjective i hi _).finrank_eq] at hr
  exact hr.symm

theorem rank_step [FiniteDimensional K G] (z : End K G) (a b : ℕ) :
    finrank K (range ((range (z^(b+a))).mkQ.comp (z^b))) +
      finrank K (G ⧸ range (z^b)) = finrank K (G ⧸ range (z^(b+a))) := by
  have hr := residual (z^b) (range (z^(b+a))).mkQ (range (z^b)).mkQ
    (Submodule.mkQ_surjective _) (Submodule.mkQ_surjective _) (by
      rw [Submodule.ker_mkQ,Submodule.ker_mkQ,sup_eq_left]
      exact imLower (by omega))
  have hh := (range ((range (z^(b+a))).mkQ.comp (z^b))).finrank_quotient_add_finrank
  rwa [hr,add_comm] at hh

theorem lose_rank [FiniteDimensional K G] (f : D × D →ₗ[K] G) (p : D →ₗ[K] U)
    (h : ∀ z, (∃ m, f (m,z) = 0) ↔ p z = 0) :
    finrank K (range (f.comp (LinearMap.inl K D D))) + finrank K (range p) =
      finrank K (range f) := by
  let I := range (f.comp (LinearMap.inl K D D))
  have hi : I ≤ range f := by
    rintro _ ⟨m,rfl⟩
    exact ⟨_,rfl⟩
  have he : range ((I.mkQ.comp f).comp (LinearMap.inr K D D)) = (range f).map I.mkQ := by
    rw [← range_comp]
    apply le_antisymm
    · rintro _ ⟨z,rfl⟩
      exact ⟨_,rfl⟩
    · rintro _ ⟨⟨m,z⟩,rfl⟩
      refine ⟨z,?_⟩
      change I.mkQ (f (0,z)) = I.mkQ (f (m,z))
      rw [← sub_eq_zero,← map_sub,← map_sub,Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact ⟨-m, by simp⟩
  have hd := imageSize ((I.mkQ.comp f).comp (LinearMap.inr K D D)) p (by
    intro z
    rw [← h]
    change I.mkQ (f (0,z)) = 0 ↔ _
    rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    constructor
    · rintro ⟨m,hm⟩
      change f (m,0) = f (0,z) at hm
      exact ⟨-m,by rw [show (-m,z) = (0,z) - (m,0) by simp, map_sub, hm, sub_self]⟩
    · rintro ⟨m,hm⟩
      refine ⟨-m,?_⟩
      change f (-m,0) = f (0,z)
      rw [show (-m,0) = (0,z) - (m,z) by simp,map_sub,hm,sub_zero])
  rw [he] at hd
  have hr := rank_at (range f) I.mkQ
  rw [Submodule.ker_mkQ,inf_eq_right.mpr hi,hd,add_comm] at hr
  exact hr

end TiedBlocks

end
end CommutingLifts
