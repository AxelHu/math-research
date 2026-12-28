module

public import CommutingLifts.CumulantsVirtual
public import CommutingLifts.CumulantsFixed

/-!
# Permutation representations of right actions
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants
namespace Virtual

open Module Finset
open scoped Classical


/-- A right action on the indexing set of the permutation basis. -/
structure RightSet (G X : Type*) [Group G] where
  act : X → G → X
  one : ∀ x, act x 1 = x
  mul : ∀ x g h, act x (g*h) = act (act x g) h

namespace RightSet
variable {G X Y I J K M : Type*} [Group G] [Field K] [AddCommGroup M] [Module K M]
    (A : RightSet G X) (B : RightSet G Y) (μ : G →* Module.End K M)

def translate (g : G) : X ≃ X where
  toFun x := A.act x g
  invFun x := A.act x g⁻¹
  left_inv x := by dsimp only; rw [← A.mul, mul_inv_cancel, A.one]
  right_inv x := by dsimp only; rw [← A.mul, inv_mul_cancel, A.one]

/-- Pullback along the right action gives a left representation on functions. -/
def perm (K : Type*) [Field K] : G →* Module.End K (X → K) where
  toFun g := {
    toFun f x := f (A.act x g)
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  map_one' := by
    ext f x
    change f (A.act x 1) = f x
    rw [A.one]
  map_mul' g h := by
    ext f x
    change f (A.act x (g*h)) = f (A.act (A.act x g) h)
    rw [A.mul]

theorem perm_apply (g : G) (f : X → K) (x : X) :
    A.perm K g f x = f (A.act x g) := rfl

theorem transport (x : X) (g : G) :
    A.perm K g (Pi.single (A.act x g) 1) = Pi.single x 1 := by
  funext y
  have he : A.act y g = A.act x g ↔ y = x := (A.translate g).injective.eq_iff
  rw [A.perm_apply, Pi.single_apply, Pi.single_apply,he]

/-- Values on the permutation basis. -/
def value (f : hom (A.perm K) μ) (x : X) : M := f.val (Pi.single x 1)

theorem covariance (f : hom (A.perm K) μ) (x : X) (g : G) :
    μ g (A.value μ f (A.act x g)) = A.value μ f x := by
  unfold value
  rw [← f.property g, A.transport]

theorem shift (f : hom (A.perm K) μ) (x : X) (g : G) :
    A.value μ f (A.act x g) = μ g⁻¹ (A.value μ f x) := by
  rw [← A.covariance μ f x g, ← mul_apply_eq_comp, ← map_mul,
    inv_mul_cancel,map_one,one_apply_eq_self]

variable [Fintype X]

theorem values_determine {f t : hom (A.perm K) μ}
    (h : ∀ x, A.value μ f x = A.value μ t x) : f = t := by
  apply Subtype.ext
  apply LinearMap.ext
  intro v
  rw [← Finset.univ_sum_single v,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro x _
  have he : Pi.single x (v x) = v x • (Pi.single x 1 : X → K) := by
    rw [← Pi.single_smul',smul_eq_mul,mul_one]
  rw [he,map_smul,map_smul]
  exact congrArg (fun m : M => v x • m) (h x)

/-- Every covariant family is realized by linear extension. -/
theorem realize (a : X → M) (ha : ∀ x g, μ g (a (A.act x g)) = a x) :
    ∃ f : hom (A.perm K) μ, ∀ x, A.value μ f x = a x := by
  let F : (X → K) →ₗ[K] M := {
    toFun v := ∑ x, v x • a x
    map_add' v w := by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
    map_smul' c v := by
      simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }
  have hF : F ∈ hom (A.perm K) μ := by
    intro g v
    change ∑ x, v (A.act x g) • a x = μ g (∑ x, v x • a x)
    rw [map_sum]
    refine Fintype.sum_equiv (A.translate g) _ _ ?_
    intro x
    change v (A.act x g) • a x = μ g (v (A.act x g) • a (A.act x g))
    rw [map_smul,ha]
  refine ⟨⟨F,hF⟩,?_⟩
  intro x
  change ∑ i, ((Pi.single x (1 : K) : X → K) i) • a i = a x
  rw [Finset.sum_eq_single_of_mem x (mem_univ _)]
  · rw [Pi.single_eq_same,one_smul]
  · intro j _ h
    rw [Pi.single_eq_of_ne h, zero_smul]

end RightSet

end Virtual
end Cumulants

end
end CommutingLifts
