module

public import CommutingLifts.CumulantsOrbitAction

/-!
# The dimension of a morphism space from a permutation representation
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants
namespace Virtual

open Module Finset
open scoped Classical


namespace RightSet
variable {G X Y I J K M : Type*} [Group G] [Field K] [AddCommGroup M] [Module K M]
    (A : RightSet G X) (B : RightSet G Y) (μ : G →* Module.End K M)

/-- Consistency of transport, with an arbitrary stabilizer presentation. -/
theorem transport_fixed (u : X) (H : Subgroup G)
    (e : ∀ g, g ∈ H ↔ A.act u g = u) (z : Schur.fixed μ H)
    (g h : G) (he : A.act u g = A.act u h) :
    μ g⁻¹ z.val = μ h⁻¹ z.val := by
  have hm : h * g⁻¹ ∈ H := by
    rw [e,A.mul,← he,← A.mul,mul_inv_cancel,A.one]
  have hz : μ (h*g⁻¹) z.val = z.val := z.property ⟨_,hm⟩
  calc
    μ g⁻¹ z.val = μ h⁻¹ (μ (h*g⁻¹) z.val) := by
      rw [← mul_apply_eq_comp,← map_mul,inv_mul_cancel_left]
    _ = μ h⁻¹ z.val := by rw [hz]

/-- Reading an equivariant linear map on the chosen basis vectors. -/
def read (u : I → X) (H : I → Subgroup G)
    (e : ∀ i g, g ∈ H i ↔ A.act (u i) g = u i) :
    hom (A.perm K) μ →ₗ[K] ((i : I) → Schur.fixed μ (H i)) where
  toFun f i := ⟨A.value μ f (u i), by
    intro g
    have h := A.covariance μ f (u i) g.val
    rw [(e i g.val).mp g.property] at h
    exact h⟩
  map_add' f k := by
    funext i
    apply Subtype.ext
    rfl
  map_smul' a f := by
    funext i
    apply Subtype.ext
    rfl

variable [Fintype X]

/-- Evaluation is bijective because values at representatives are exactly
arbitrary vectors fixed by their stabilizers. -/
theorem read_bijective (π : X → I) (u : I → X) (p : ∀ i, π (u i) = i)
    (s : ∀ x g, π (A.act x g) = π x)
    (t : ∀ x, ∃ g, A.act (u (π x)) g = x) (H : I → Subgroup G)
    (e : ∀ i g, g ∈ H i ↔ A.act (u i) g = u i) :
    Function.Bijective (A.read μ u H e) := by
  constructor
  · intro f k h
    apply A.values_determine
    intro x
    obtain ⟨g,hg⟩ := t x
    have he : A.value μ f (u (π x)) = A.value μ k (u (π x)) :=
      congrArg Subtype.val (congrFun h (π x))
    rw [← hg,A.shift,A.shift,he]
  · intro z
    choose d hd using t
    let a : X → M := fun x => μ (d x)⁻¹ (z (π x)).val
    have hx (x : X) (i : I) (g : G) (h : A.act (u i) g = x) :
        a x = μ g⁻¹ (z i).val := by
      have he : π x = i := (congrArg π h).symm.trans ((s _ _).trans (p _))
      subst i
      exact A.transport_fixed μ _ _ (e _) (z _) (d x) g ((hd x).trans h.symm)
    have ha (x : X) (g : G) : μ g (a (A.act x g)) = a x := by
      have he : A.act (u (π x)) (d x * g) = A.act x g := by rw [A.mul,hd]
      rw [hx _ _ _ he,mul_inv_rev,← mul_apply_eq_comp,← map_mul,mul_inv_cancel_left]
    obtain ⟨f,hf⟩ := A.realize μ a ha
    refine ⟨f,?_⟩
    funext i
    apply Subtype.ext
    change A.value μ f (u i) = (z i).val
    rw [hf,hx _ i 1 (A.one _),inv_one,map_one,one_apply_eq_self]

/-- Frobenius reciprocity for any finite indexed family of right orbits. -/
theorem by_orbits [Fintype I] [Module.Finite K M]
    (π : X → I) (u : I → X) (p : ∀ i, π (u i) = i)
    (s : ∀ x g, π (A.act x g) = π x)
    (t : ∀ x, ∃ g, A.act (u (π x)) g = x) (H : I → Subgroup G)
    (e : ∀ i g, g ∈ H i ↔ A.act (u i) g = u i) :
    pairing (A.perm K) μ = ∑ i, (finrank K (Schur.fixed μ (H i)) : ℤ) := by
  let l := LinearEquiv.ofBijective (A.read μ u H e) (A.read_bijective μ π u p s t H e)
  rw [pairing,l.finrank_eq,Module.finrank_pi_fintype,Nat.cast_sum]

end RightSet

end Virtual
end Cumulants

end
end CommutingLifts
