module

public import PriceLine.Path

/-!
# Detour and direct distances

All comparisons in this file hold in any pseudometric space, including
placements with coincident sites. The final identity for a monotone
real placement uses no strictly positive gap assumption.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Line

open Finset

variable {X : Type*} [PseudoMetricSpace X] {n : ℕ}

def edge (x : Fin (n+1) → X) (j : Fin n) : ℝ := dist (x j.castSucc) (x j.succ)

def fromLeft (x : Fin (n+1) → X) (i : Fin (n+1)) : ℝ := dist (x 0) (x i)

def toRight (x : Fin (n+1) → X) (i : Fin (n+1)) : ℝ := dist (x i) (x (Fin.last n))

def span (x : Fin (n+1) → X) : ℝ := dist (x 0) (x (Fin.last n))

def detour (x : Fin (n+1) → X) : ℝ := (∑ j, edge x j) - span x

def excess (x : Fin (n+1) → X) (i : Fin (n+1)) : ℝ :=
  fromLeft x i + toRight x i - span x

variable (x : Fin (n+1) → X)

theorem fromLeft_le (i : Fin (n+1)) : fromLeft x i ≤ before (edge x) i := by
  induction i using Fin.induction with
  | zero => simp [fromLeft,before]
  | succ j ih =>
    rw [before_step]
    exact (dist_triangle (x 0) (x j.castSucc) (x j.succ)).trans (add_le_add ih le_rfl)

theorem toRight_le (i : Fin (n+1)) : toRight x i ≤ after (edge x) i := by
  induction i using Fin.reverseInduction with
  | last =>
    rw [toRight,dist_self,after]
    exact (sum_eq_zero fun j _ => ite_eq_right (not_le_of_gt j.isLt)).symm.le
  | cast j ih =>
    rw [after_step]
    exact (dist_triangle (x j.castSucc) (x j.succ) (x (Fin.last n))).trans
      (add_le_add le_rfl ih)

theorem excess_nonneg (i : Fin (n+1)) : 0 ≤ excess x i :=
  sub_nonneg.mpr (dist_triangle _ _ _)

theorem excess_le (i : Fin (n+1)) : excess x i ≤ detour x := by
  rw [excess,detour,← before_after _ i]
  exact sub_le_sub (add_le_add (fromLeft_le x i) (toRight_le x i)) le_rfl

theorem detour_nonneg : 0 ≤ detour x := (excess_nonneg x 0).trans (excess_le x 0)

theorem excess_zero : excess x 0 = 0 := by simp [excess,fromLeft,toRight,span]

theorem excess_last : excess x (Fin.last n) = 0 := by simp [excess,fromLeft,toRight,span]

theorem detour_sorted {y : Fin (n+1) → ℝ} (hy : Monotone y) : detour y = 0 := by
  have he (i : Fin (n+1)) : before (edge y) i = y i - y 0 := by
    induction i using Fin.induction with
    | zero => simp [before]
    | succ j ih =>
      have hj : j.castSucc ≤ j.succ := by simp [Fin.le_iff_val_le_val]
      rw [before_step,ih,edge,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr (hy hj))]
      ring
  rw [detour,← before_after _ (Fin.last n),he]
  have hz : after (edge y) (Fin.last n) = 0 :=
    sum_eq_zero fun j _ => ite_eq_right (not_le_of_gt j.isLt)
  rw [hz,add_zero,span,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr (hy (Fin.zero_le _)))]
  ring

end PhasePrices.Line
