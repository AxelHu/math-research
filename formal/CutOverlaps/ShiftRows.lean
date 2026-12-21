import CutOverlaps.ShiftAggregate

/-! Dispersion of one coordinate against all remaining
summands yields exactly the off-diagonal row budget. -/

noncomputable section
open Finset
namespace CutOverlaps.Dictionary.Narrow

variable {Ω : Type*} {m : ℕ}

theorem root_sum (T : Finset (Fin m)) (a : Fin m → ℝ) (nn : ∀ i, 0 ≤ a i) :
    Real.sqrt (∑ i ∈ T, a i) ≤ ∑ i ∈ T, Real.sqrt (a i) := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih =>
    rw [sum_insert hi,sum_insert hi]
    refine le_trans ?_ (add_le_add le_rfl ih)
    have h : 0 ≤ ∑ j ∈ T, a j := sum_nonneg fun j _ => nn j
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [add_sq,Real.sq_sqrt (nn i),Real.sq_sqrt h]
    exact add_le_add (le_add_of_nonneg_right (by positivity)) le_rfl

theorem charge (B : Fin m → Bill Ω) (C : Set Ω) (i : Fin m) :
    Real.sqrt (B i C * ∑ j ∈ univ.erase i, B j C) ≤ pairs B C := by
  rw [mul_sum]
  exact (root_sum _ _ (fun j => mul_nonneg ((B i).nn C) ((B j).nn C))).trans (row B C i)

theorem geometric_pair (B : Fin m → Bill Ω) (C : Set Ω) (i : Fin m)
    {s u v t : ℝ} (hs : 0 ≤ s) (hv : 0 ≤ v) (ht : 0 ≤ t)
    (first : s*u ≤ t*B i C) (rest : s*v ≤ t*∑ j ∈ univ.erase i, B j C) :
    s*Real.sqrt (u*v) ≤ t*pairs B C := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (charge B C i) ht)
  have h := mul_le_mul first rest (mul_nonneg hs hv) (mul_nonneg ht ((B i).nn C))
  have e (a b c : ℝ) : a*b * (a*c) = a^2*(b*c) := by ring
  rw [e,e] at h
  have w := Real.sqrt_le_sqrt h
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hs,
    Real.sqrt_mul (sq_nonneg t),Real.sqrt_sq ht] at w
  exact w

end CutOverlaps.Dictionary.Narrow
