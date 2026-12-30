module

public import Mathlib.Algebra.Category.Grp.Injective
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

@[expose] public section

/-! # The additive circle and its complex exponential -/

noncomputable section

namespace FourCircle

def angle (z : Circle) : UnitAddCircle :=
  (AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)).symm z

theorem angle_exp (t : UnitAddCircle) : angle t.toCircle = t := by
  rw [angle,← AddCircle.homeomorphCircle_apply one_ne_zero,Homeomorph.symm_apply_apply]

theorem exp_angle (z : Circle) : (angle z).toCircle = z := by
  rw [angle,← AddCircle.homeomorphCircle_apply one_ne_zero,Homeomorph.apply_symm_apply]

theorem exp_sum {K : Type*} (s : Finset K) (f : K → UnitAddCircle) :
    AddCircle.toCircle (∑ k ∈ s, f k) = ∏ k ∈ s, (f k).toCircle := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih => rw [Finset.sum_insert hk,Finset.prod_insert hk,AddCircle.toCircle_add,ih]

end FourCircle
