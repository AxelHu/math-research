module

public import CommutingLifts.CumulantsVirtualHom

/-!
# A common summand from a nonzero intertwiner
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

/-- A split summand of a representation. -/
structure Split (ρ : G →* Module.End K A) (τ : G →* Module.End K B) where
  p : A →ₗ[K] B
  i : B →ₗ[K] A
  hp : p ∈ hom ρ τ
  hi : i ∈ hom τ ρ
  pi : ∀ x, p (i x) = x

section Average

variable [Fintype G]

def average (f : A →ₗ[K] B) : A →ₗ[K] B :=
  (Fintype.card G : K)⁻¹ • ∑ g : G, (τ g).comp (f.comp (ρ g⁻¹))

theorem average_apply (f : A →ₗ[K] B) (x : A) :
    average ρ τ f x = (Fintype.card G : K)⁻¹ • ∑ g : G, τ g (f (ρ g⁻¹ x)) := by
  rw [average,LinearMap.smul_apply,LinearMap.sum_apply]
  rfl

theorem average_mem (f : A →ₗ[K] B) : average ρ τ f ∈ hom ρ τ := by
  intro h x
  rw [average_apply,average_apply,map_smul,map_sum]
  congr 1
  symm
  refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ ?_
  intro g
  change τ h (τ g (f (ρ g⁻¹ x))) = τ (h*g) (f (ρ (h*g)⁻¹ (ρ h x)))
  rw [← mul_apply_eq_comp (ρ _), ← map_mul, mul_inv_rev, mul_assoc,
    inv_mul_cancel, mul_one, map_mul, mul_apply_eq_comp]

variable {ρ τ} [CharZero K] {f : A →ₗ[K] B}

/-- A linear generalized inverse exists over a field. Its averaging still
splits the image and produces a morphism in the opposite direction. -/
theorem splitting (hf : f ∈ hom ρ τ) :
    ∃ j : B →ₗ[K] A, j ∈ hom τ ρ ∧ ∀ x, f (j (f x)) = f x := by
  obtain ⟨u,hu⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨v,hv⟩ := f.range.subtype.exists_leftInverse_of_injective f.range.ker_subtype
  let j := u.comp v
  have h₀ (x : A) : f (j (f x)) = f x := by
    have e : v (f x) = f.rangeRestrict x := DFunLike.congr_fun hv (f.rangeRestrict x)
    rw [show j (f x) = u (v (f x)) from rfl,e]
    exact congrArg Subtype.val
      (show f.rangeRestrict (u (f.rangeRestrict x)) = f.rangeRestrict x from
        DFunLike.congr_fun hu (f.rangeRestrict x))
  refine ⟨average τ ρ j,average_mem _ _ _,?_⟩
  intro x
  have ht (g : G) : f (ρ g (j (τ g⁻¹ (f x)))) = f x := by
    rw [← hf g⁻¹ x, hf g, h₀, ← hf g, ← mul_apply_eq_comp, ← map_mul,
      mul_inv_cancel,map_one,one_apply_eq_self]
  have hn : (Fintype.card G : K) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  rw [average_apply,map_smul,map_sum]
  simp_rw [ht]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul K, inv_smul_smul₀ hn]

theorem reverse_pos [FiniteDimensional K A] [FiniteDimensional K B]
    (h : 0 < pairing ρ τ) : 0 < pairing τ ρ := by
  obtain ⟨f,hf,hn⟩ := exists_nonzero h
  obtain ⟨j,hj,e⟩ := splitting hf
  refine pairing_pos hj ?_
  rintro rfl
  apply hn
  ext x
  exact (e x).symm.trans (map_zero f)

end Average

variable {ρ τ} {f : A →ₗ[K] B} {j : B →ₗ[K] A}

/-- The common component is the concrete range of the given morphism. -/
def image (hf : f ∈ hom ρ τ) : G →* Module.End K f.range :=
  restrict τ f.range (by
    rintro g _ ⟨x,rfl⟩
    exact ⟨ρ g x,hf g x⟩)

theorem incl (hf : f ∈ hom ρ τ) : f.range.subtype ∈ hom (image hf) τ :=
  fun _ _ => rfl

theorem proj (hf : f ∈ hom ρ τ) : f.rangeRestrict ∈ hom ρ (image hf) :=
  fun g x => Subtype.ext (hf g x)

theorem proj_incl (e : ∀ x, f (j (f x)) = f x) (y : f.range) :
    f.rangeRestrict (j y.val) = y := by
  obtain ⟨x,hx⟩ := y.property
  apply Subtype.ext
  change f (j y.val) = y.val
  rw [← hx,e]

def domain (hf : f ∈ hom ρ τ) (hj : j ∈ hom τ ρ) (e : ∀ x, f (j (f x)) = f x) :
    Split ρ (image hf) where
  p := f.rangeRestrict
  i := j.comp f.range.subtype
  hp := proj hf
  hi := comp_mem hj (incl hf)
  pi := proj_incl e

def codomain (hf : f ∈ hom ρ τ) (hj : j ∈ hom τ ρ) (e : ∀ x, f (j (f x)) = f x) :
    Split τ (image hf) where
  p := f.rangeRestrict.comp j
  i := f.range.subtype
  hp := comp_mem (proj hf) hj
  hi := incl hf
  pi := proj_incl e

end Virtual
end Cumulants

end
end CommutingLifts
