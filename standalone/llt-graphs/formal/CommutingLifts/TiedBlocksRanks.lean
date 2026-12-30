module
public import CommutingLifts.TiedBlocksLattice

/-!
# Band ranks from finite-codimension lattices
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

theorem imageSize (f : D →ₗ[K] G) (g : D →ₗ[K] W) (h : ∀ a, f a = 0 ↔ g a = 0) :
    finrank K (range f) = finrank K (range g) := by
  refine equalSize f.rangeRestrict g.rangeRestrict ?_ ?_ ?_
  · rintro ⟨_,a,rfl⟩
    exact ⟨a,rfl⟩
  · rintro ⟨_,a,rfl⟩
    exact ⟨a,rfl⟩
  · intro q
    rw [Subtype.ext_iff, Subtype.ext_iff]
    exact h q

theorem residual (f : G →ₗ[K] D) (w : D →ₗ[K] U) (z : D →ₗ[K] W)
    (hw : Function.Surjective w) (hz : Function.Surjective z)
    (h : range f ⊔ ker w = ker z) :
    finrank K (U ⧸ range (w.comp f)) = finrank K W := by
  refine equalSize ((range (w.comp f)).mkQ.comp w) z
    ((Submodule.mkQ_surjective _).comp hw) hz ?_
  intro a
  rw [comp_apply,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero, range_comp,
    ← Submodule.mem_comap, Submodule.comap_map_eq, h, mem_ker]

namespace Pencil

variable (L : Pencil K D G)

def k (b : ℕ) := finrank K (G ⧸ range (L.t^b))

variable [FiniteDimensional K D] [FiniteDimensional K G]

theorem calc_size (b l j : ℕ) (f : U →ₗ[K] (ℕ → D))
    (h : range f ⊔ ker (L.pack b l) = L.lat j) :
    finrank K (range ((L.pack b l).comp f)) + L.k j = l * finrank K D + L.k b := by
  have hr := residual f (L.pack b l) ((range (L.t^j)).mkQ.comp L.g) (L.pack_surj b l)
    ((Submodule.mkQ_surjective _).comp L.surj)
    (by rw [ker_comp, Submodule.ker_mkQ]; exact h)
  have ht := (range ((L.pack b l).comp f)).finrank_quotient_add_finrank
  rw [hr, add_comm, finrank_prod, Module.finrank_pi_fintype] at ht
  simpa [k] using ht

theorem joint_rank (b l : ℕ) :
    finrank K (range ((L.pack b l).comp (L.joint b))) = l * finrank K D :=
  Nat.add_right_cancel (L.calc_size b l b _ (L.ker_joint b l))

theorem single_rank (b l : ℕ) :
    finrank K (range ((L.pack b l).comp L.p)) + L.k (l+b) = l * finrank K D + L.k b :=
  L.calc_size b l (l+b) _ (L.ker_add b l)

end Pencil

end TiedBlocks

end
end CommutingLifts
