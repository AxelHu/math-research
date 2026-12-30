module
public import CommutingLifts.CollisionsBooleanLayers

/-!
# A polynomial lifting of every incidence column
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Collisions

open Cumulants Cumulants.Stock Equiv Finset Module
open scoped Classical

namespace Boolean
variable {U K : Type*} [LinearOrder U] [Field K] {b r k n : ℕ}

open Regular
variable [Fintype U] (B : Finset U)

open MvPolynomial Cumulants.Restrictions
variable {C T : Type*} [LinearOrder C] [LinearOrder T] [Fintype C] [Fintype T]
    {g : Grid U C T} {s : ℕ} (D : g.Setting s) (E : Finset U)


def mon (K : Type*) [Field K] (w : Std U) : MvPolynomial U K :=
  ∏ t ∈ E, X (((std U).symm w)⁻¹ t)

omit [Fintype U] in
theorem difference (K : Type*) [Field K] (i j v : U) :
    X i - X j ∣ ((X v : MvPolynomial U K) - X (swap i j v)) := by
  rw [swap_apply_def]
  split
  · subst v
    exact dvd_rfl
  split
  · subst v
    rw [← neg_sub (X i : MvPolynomial U K) (X j)]
    exact dvd_neg.mpr dvd_rfl
  rw [sub_self]
  exact dvd_zero _

theorem mul_congr_dvd {R : Type*} [CommRing R] {p x x' y y' : R}
    (h : p ∣ x-x') (k : p ∣ y-y') : p ∣ x*y-x'*y' := by
  rw [show x*y-x'*y' = (x-x')*y + x'*(y-y') by ring]
  exact dvd_add (dvd_mul_of_dvd_left h _) (dvd_mul_of_dvd_right k _)

omit [Fintype U] in
theorem permute (K : Type*) [Field K] (σ : Perm U) (i j : U) :
    (X i - X j : MvPolynomial U K) ∣
      mon E K (std U σ) - mon E K (std U (σ * swap i j)) := by
  simp only [mon,Equiv.symm_apply_apply,mul_inv_rev,swap_inv,Perm.mul_apply]
  induction E using Finset.induction_on with
  | empty => simp
  | @insert a E ha ih =>
    rw [prod_insert ha,prod_insert ha]
    exact mul_congr_dvd (difference K _ _ _) ih

omit [Fintype U] in
theorem spline (K : Type*) [Field K] (G : U → U → Prop) : (standard U).Spl G (mon E K) := by
  intro i j _ w
  obtain ⟨σ,rfl⟩ := (std U).surjective w
  rw [std_act]
  exact permute E K σ i j

end Boolean

end Collisions

end
end CommutingLifts
