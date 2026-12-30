module
public import Splitting.Exceptional
public import Splitting.PairLift

/-!
# From unweighted partition flags to integral lifting
-/

@[expose] public section

namespace PhasePrices.Splitting
noncomputable section


namespace Lift
open Matrix Finset

variable {I J R k : Type*} [CommRing R] [CommRing k]

namespace System
open Sites
variable {ι : Type*} [Finite ι] [Fintype I] [DecidableEq I] (P : System I R)

variable {P} {E : (I → R) ≃ₗ[R] (ι → R)}

/-- The image of the full exceptional matrix splits: sum the retractions
on distinct heights. -/
theorem Presentation.project_exceptional (s : P.Presentation E) :
    ∃ g : (I → R) →ₗ[R] (I → R), (∀ x, g x ∈ P.exceptional.range) ∧
      ∀ x, g (P.exceptional x) = P.exceptional x := by
  choose f hf hfix using s.project
  let T (r : ℕ) := P.slice r ∘ₗ f r ∘ₗ P.atHeight r
  refine ⟨∑ r ∈ univ.image P.h, T r, ?_, ?_⟩
  · intro x
    rw [LinearMap.sum_apply]
    exact Submodule.sum_mem _ fun r _ => P.slice_image (hf r _)
  · intro x
    have hh (r : ℕ) : T r (P.exceptional x) = P.atHeight r (P.exceptional x) := by
      unfold T
      rw [LinearMap.comp_apply,LinearMap.comp_apply,hfix _ _ (P.exceptional_total r x),
        P.exceptional_at]
    ext i
    rw [LinearMap.sum_apply,Finset.sum_apply,sum_eq_single_of_mem (P.h i)
      (mem_image_of_mem P.h (mem_univ i))]
    · simp only [hh,height_apply,ite_true]
    · intro r _ hr
      rw [hh, height_apply, ite_eq_right (Ne.symm hr)]

/-- A retraction onto the image gives a generalized inverse, by lifting
the images of a basis. -/
theorem Presentation.split_special (s : P.Presentation E) : P.SplitSpecial := by
  obtain ⟨g,hg,hfix⟩ := s.project_exceptional
  choose w hw using fun i => LinearMap.mem_range.mp (hg ((Pi.basisFun R I) i))
  let W : (I → R) →ₗ[R] (I → R) := (Pi.basisFun R I).constr R w
  have hW : P.exceptional ∘ₗ W = g := by
    apply (Pi.basisFun R I).ext
    intro i
    unfold W
    rw [LinearMap.comp_apply,Module.Basis.constr_basis]
    exact hw i
  refine ⟨LinearMap.toMatrix' W, Matrix.toLin'.injective ?_⟩
  change (P.special * LinearMap.toMatrix' W * P.special).mulVecLin = P.special.mulVecLin
  rw [Matrix.mulVecLin_mul,Matrix.mulVecLin_mul,LinearMap.mulVecLin_toMatrix']
  change (P.exceptional ∘ₗ W) ∘ₗ P.exceptional = P.exceptional
  rw [hW]
  exact LinearMap.ext hfix

variable {κ : Type*} [Finite κ] [Fintype J] [DecidableEq J]
  {Q : System J R} {F : (J → R) ≃ₗ[R] (κ → R)} {X Y : Matrix I J k}

/-- Lifting from the partition presentations of the two systems.
In particular no rank condition on a submatrix has to be assumed. -/
theorem Presentation.weighted_lift (ρ : Reduction R k)
    (hp : P.Presentation E) (hq : Q.Presentation F)
    {e : ℕ} (he : 2 ≤ e) (hb : ∀ i, P.b i ≤ e) (g : Graded P Q ρ.π e X Y) :
    ∃ A B : Matrix I J R, A.map ρ.π = X ∧ B.map ρ.π = Y ∧
      Down P Q A ∧ Down P Q B ∧
      (∀ i j, ρ.p ^ P.a i ∣ weighted P Q ρ.p A i j * ρ.p ^ Q.a j) ∧
      (∀ i j, ρ.p ^ P.b i ∣ weighted P Q ρ.p B i j * ρ.p ^ Q.b j) ∧
      (∀ i j, ρ.p ^ e ∣ (weighted P Q ρ.p A * Q.transition ρ.p -
        P.transition ρ.p * weighted P Q ρ.p B) i j) := by
  exact Lift.weighted_lift ρ hp.split_special hq.split_special he hb g

end System

end Lift

end
end PhasePrices.Splitting
