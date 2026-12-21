import PhaseDetection.Local
import PhaseDetection.Mixing
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.Normed.Ring.Finite

/-!
# Locality for arbitrary primitive complex characters

A primitive character on an extension field need not be injective.
If the phase factors, its value on the defect is trivial after scaling
the rows by every scalar. Two squares then give every field multiplier,
which is enough to apply primitivity.
-/

namespace PhaseDetection.Local

open Glue Refinement

variable {F V I J : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- Characters take finite sums to products. -/
theorem char_sum {A B : Type*} [AddCommMonoid A] [CommMonoid B] (χ : AddChar A B)
    (s : Finset I) (f : I → A) : χ (∑ i ∈ s, f i) = ∏ i ∈ s, χ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, AddChar.map_add_eq_mul, ih]

/-- Every character of a finite field can be written in angle coordinates. -/
theorem angles [Fintype F] (ψ : AddChar F ℂ) :
    ∃ ι : F →+ UnitAddCircle, ∀ x, ψ x = (AddCircle.toCircle (ι x) : ℂ) := by
  let u (x : F) : Circle := ⟨ψ x, mem_sphere_zero_iff_norm.mpr (ψ.norm_apply x)⟩
  let e := AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)
  let a (x : F) := e.symm (u x)
  have ha (x : F) : (AddCircle.toCircle (a x) : ℂ) = ψ x := by
    rw [← AddCircle.homeomorphCircle_apply one_ne_zero]
    exact congrArg (fun t : Circle => (t : ℂ)) (e.apply_symm_apply (u x))
  refine ⟨{ toFun := a, map_zero' := ?_, map_add' := ?_ }, fun x => (ha x).symm⟩
  · apply AddCircle.injective_toCircle one_ne_zero
    apply Circle.ext
    rw [ha, AddChar.map_zero_eq_one, AddCircle.toCircle_zero, Circle.coe_one]
  · intro x y
    apply AddCircle.injective_toCircle one_ne_zero
    apply Circle.ext
    rw [ha, AddCircle.toCircle_add, Circle.coe_mul, ha, ha, AddChar.map_add_eq_mul]

variable [Fintype J] {L : J → V →ₗ[F] F} {Q : QuadraticForm F V} {ψ : AddChar F ℂ}

/-- A separate arbitrary unit complex number for each column and each value. -/
def Products (L : J → V →ₗ[F] F) (f : V → ℂ) : Prop :=
  ∃ h : J → F → Circle, ∀ x, f x = ∏ j, (h j (L j x) : ℂ)

/-- Factorization implies cancellation on every balanced table. -/
theorem Products.trivial [Fintype I] (h : Products L (ψ ∘ Q))
    {π τ : J → Equiv.Perm I} {X Y : I → V} (hm : Match L π τ X Y) :
    ψ (defect Q X Y) = 1 := by
  obtain ⟨g, hg⟩ := h
  have sums : ψ (∑ i, Q (X i)) = ψ (∑ i, Q (Y i)) := by
    rw [char_sum, char_sum]
    change (∏ i, (ψ ∘ Q) (X i)) = ∏ i, (ψ ∘ Q) (Y i)
    simp_rw [hg]
    rw [Finset.prod_comm, Finset.prod_comm (s := Finset.univ (α := I))]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← Equiv.prod_comp (π j) (fun i => (g j (L j (X i)) : ℂ))]
    exact Finset.prod_congr rfl fun i _ => by rw [(hm j i).1]
  rw [defect, sub_eq_add_neg, AddChar.map_add_eq_mul, sums, ← AddChar.map_add_eq_mul,
    add_neg_cancel, AddChar.map_zero_eq_one]

variable [Fintype F]

/-- Scaling all rows makes primitivity sufficient even when ψ is not injective. -/
theorem Products.invisible (h : Products L (ψ ∘ Q)) (hψ : ψ.IsPrimitive) :
    Invisible L Q := by
  intro _ k _ π X Y hm
  have squares (t : F) : ψ (defect Q X Y * t^2) = 1 := by
    have eq := h.trivial (hm.scale_rows t)
    rw [defect_scale] at eq
    exact eq
  by_contra hn
  apply hψ hn
  refine AddChar.ext _ _ fun a => ?_
  obtain ⟨s, t, hst⟩ := Mixing.sum_two_squares a
  rw [AddChar.mulShift_apply, ← hst, mul_add, AddChar.map_add_eq_mul, squares, squares,
    one_mul, AddChar.one_apply]

/-- The other direction needs no nontriviality assumption. -/
theorem products_of_invisible [Nonempty J] [Fintype V] (h : Invisible L Q) (ψ : AddChar F ℂ) :
    Products L (ψ ∘ Q) := by
  obtain ⟨ι, hi⟩ := angles ψ
  obtain ⟨g, hg⟩ := factors_of_invisible h ι
  refine ⟨fun j t => AddCircle.toCircle (g j t), fun x => ?_⟩
  rw [Function.comp_apply, hi]
  change (AddCircle.toCircle_addChar ((ι ∘ Q) x) : ℂ) = _
  rw [hg x, char_sum]
  exact map_prod Circle.coeHom _ _

/-- An exact criterion for factorization into arbitrary local unit phases. -/
theorem invisible_iff_products [Nonempty J] [Fintype V] (L : J → V →ₗ[F] F)
    (Q : QuadraticForm F V) {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) :
    Invisible L Q ↔ Products L (ψ ∘ Q) :=
  ⟨fun h => products_of_invisible h ψ, fun h => h.invisible hψ⟩

end PhaseDetection.Local
