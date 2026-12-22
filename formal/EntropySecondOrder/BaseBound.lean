import EntropySecondOrder.AverageBound
import EntropySecondOrder.Normalization

/-!
# From one-pair estimates to the weighted splice inequality
-/

noncomputable section
open MeasureTheory Real Finset Filter
open scoped Topology

namespace EntropySecondOrder
open EntropyIncrements EntropyIncrements.Gauss

variable {J : Type*} [Fintype J] {w L : J → ℝ} {H : ℝ} (D : RealData w H L)

theorem splice_nonneg {c x : ℝ} (hc : 1 < c) (hx : 0 ≤ x) :
    0 ≤ splice c (exp x) := by
  rw [← splice_one hc.le]
  exact (splice_increasing hc).monotoneOn Set.self_mem_Ici
    (one_le_exp_iff.mpr hx) (one_le_exp_iff.mpr hx)

theorem splice_power (e : Tests D) {c : ℝ} (hc : 63 ≤ c) :
    (∑ j, w j * splice c (exp (L j))) ≤ splice c (exp H) := by
  have hc' : 1 < c := by linarith
  have hH := profile_nonnegative D.full
  have hL (j) := profile_nonnegative (D.part j)
  have hb (j) : splice c (exp (L j)) ≤ splice c (exp H) :=
    (splice_increasing hc').monotoneOn (one_le_exp_iff.mpr (hL j))
      (one_le_exp_iff.mpr hH) (exp_le_exp.mpr (D.part_le j))
  by_contra! h
  obtain ⟨p,s,hp,hp₁,hs,hw,hd⟩ := normalize D.weight
    (fun j => splice_nonneg hc' (hL j)) hb (splice_nonneg hc' hH) h
  apply (cost_budget D hs hp₁ hw e).not_gt
  refine strict_average hp hp₁ fun j hj => ?_
  by_contra! hv
  exact (hd j hj).not_ge (((e j).splice_bound (hs j) hc).trans
    ((splice_increasing hc').monotoneOn
      (one_le_exp_iff.mpr (expense_nonnegative D e hs j)) (one_le_exp_iff.mpr hH)
      (exp_le_exp.mpr hv)))

end EntropySecondOrder
