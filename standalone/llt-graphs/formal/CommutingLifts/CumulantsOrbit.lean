module

public import CommutingLifts.CumulantsOrbitFixed

/-!
# Pairing of permutation modules by joint orbits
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

theorem diagonal (f : hom (A.perm K) (B.perm K)) (x : X) (y : Y) (g : G) :
    A.value (B.perm K) f (A.act x g) (B.act y g) = A.value (B.perm K) f x y :=
  congrFun (A.covariance (B.perm K) f x g) y

/-- Evaluate the matrix entries at representatives of the joint orbits. -/
def sample (K : Type*) [Field K] (r : J → X) (q : J → Y) :
    hom (A.perm K) (B.perm K) →ₗ[K] (J → K) where
  toFun f j := A.value (B.perm K) f (r j) (q j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The dimension is the number of joint orbits. Only the source
indexing set and the orbit indexing set have to be finite. -/
theorem pair_orbits (K : Type*) [Field K] [Fintype X] [Fintype J] (π : X → Y → J)
    (p : ∀ j, ∃ x y, π x y = j)
    (s : ∀ x y g, π (A.act x g) (B.act y g) = π x y)
    (t : ∀ x y x' y', π x y = π x' y' → ∃ g, A.act x g = x' ∧ B.act y g = y') :
    pairing (A.perm K) (B.perm K) = (Fintype.card J : ℤ) := by
  choose r q hp using p
  have hb : Function.Bijective (A.sample B K r q) := by
    constructor
    · intro f k h
      apply A.values_determine
      intro x
      funext y
      let j := π x y
      obtain ⟨g,hx,hy⟩ := t x y (r j) (q j) (hp j).symm
      rw [← A.diagonal B f x y g,← A.diagonal B k x y g,hx,hy]
      exact congrFun h j
    · intro w
      let a : X → Y → K := fun x y => w (π x y)
      have h (x : X) (g : G) : B.perm K g (a (A.act x g)) = a x := by
        funext y
        exact congrArg w (s x y g)
      obtain ⟨f,hf⟩ := A.realize (B.perm K) a h
      refine ⟨f,?_⟩
      funext j
      change A.value (B.perm K) f (r j) (q j) = w j
      rw [hf]
      exact congrArg w (hp j)
  rw [pairing,(LinearEquiv.ofBijective _ hb).finrank_eq,Module.finrank_pi]

end RightSet

end Virtual
end Cumulants

end
end CommutingLifts
