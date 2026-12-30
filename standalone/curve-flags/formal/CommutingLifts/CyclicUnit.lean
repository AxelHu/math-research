module
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-!
# An automorphism in the simultaneous centralizer
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cyclic

open Module Function

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

section
variable [FiniteDimensional K V]

private theorem scalar_sub_bijective {a : End K V} {c : K} (h : c ∉ spectrum K a) :
    Bijective ⇑(algebraMap K (End K V) c - a) := by
  have i := LinearMap.ker_eq_bot.mp ((LinearMap.isUnit_iff_ker_eq_bot _).mp
    (spectrum.notMem_iff.mp h))
  exact ⟨i, LinearMap.injective_iff_surjective.mp i⟩

/-- If two endomorphisms exchange two vectors in opposite directions,
one can transport the first vector by an automorphism commuting with
every common symmetry. No invertibility of the two maps is assumed. -/
theorem simultaneous_unit [Infinite K] {a b : End K V} {u v : V}
    (hu : a u = v) (hv : b v = u) :
    ∃ e : V ≃ₗ[K] V, e u = v ∧ ∀ S : End K V,
      (∀ x, S (a x) = a (S x)) → (∀ x, S (b x) = b (S x)) →
      ∀ x, S (e x) = e (S x) := by
  obtain ⟨t, ht⟩ := ((a.finite_spectrum.union
    (b.finite_spectrum.image Inv.inv)).insert 0).exists_notMem
  have z : t ≠ 0 := fun e => ht (Or.inl e)
  have ha : t ∉ spectrum K a := fun e => ht (Or.inr (Or.inl e))
  have hb : t⁻¹ ∉ spectrum K b :=
    fun e => ht (Or.inr (Or.inr ⟨t⁻¹, e, inv_inv _⟩))
  let f := LinearEquiv.ofBijective _ (scalar_sub_bijective ha)
  let g := LinearEquiv.ofBijective _ (scalar_sub_bijective hb)
  let m := LinearEquiv.smulOfNeZero K V (-t⁻¹) (neg_ne_zero.mpr (inv_ne_zero z))
  let e := (f.trans m).trans g.symm
  have he (x : V) : g (e x) = -t⁻¹ • (t • x - a x) := by
    change g (g.symm (m (f x))) = _
    rw [LinearEquiv.apply_symm_apply]
    rfl
  have hg (x : V) : g x = t⁻¹ • x - b x := rfl
  refine ⟨e, g.injective ?_, ?_⟩
  · rw [he, hg, hu, hv, neg_smul, smul_sub, inv_smul_smul₀ z, neg_sub]
  · intro S sa sb x
    apply g.injective
    have h (y : V) : g (S y) = S (g y) := by
      rw [hg, hg, map_sub, map_smul, sb]
    rw [h, he, he, map_smul, map_sub, map_smul, sa]

end

end Cyclic

end
end CommutingLifts
