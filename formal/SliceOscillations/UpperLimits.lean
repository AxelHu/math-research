import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Finite nonnegative sums and upper limits. Infinitely many terms
cannot be interchanged this way without extra bounds. -/

noncomputable section
namespace SliceOscillations.UpperLimits

open Filter
open scoped ENNReal

theorem add (a b : ℕ → ℝ≥0∞) :
    limsup (fun n => a n + b n) atTop ≤ limsup a atTop + limsup b atTop := by
  simp only [limsup_eq_iInf_iSup_of_nat']
  rw [ENNReal.iInf_add]
  refine le_iInf fun m => ?_
  rw [ENNReal.add_iInf]
  refine le_iInf fun n => (iInf_le _ (m+n)).trans ?_
  refine iSup_le fun j => add_le_add ?_ ?_
  · exact le_iSup_of_le (j+n) (by rw [show j+(m+n) = j+n+m by omega])
  exact le_iSup_of_le (j+m) (by rw [Nat.add_assoc])

theorem sum {ι : Type*} (S : Finset ι) (a : ι → ℕ → ℝ≥0∞) :
    limsup (fun n => ∑ i ∈ S, a i n) atTop ≤ ∑ i ∈ S, limsup (a i) atTop := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (add (a i) _).trans (add_le_add le_rfl ih)

theorem scale {c : ℝ≥0∞} (nz : c ≠ 0) (fin : c ≠ ∞) (a : ℕ → ℝ≥0∞) :
    limsup (fun n => c * a n) atTop = c * limsup a atTop := by
  simp only [limsup_eq_iInf_iSup_of_nat',ENNReal.mul_iInf_of_ne nz fin,ENNReal.mul_iSup]

theorem shift (a : ℕ → ℝ≥0∞) (m : ℕ) :
    limsup a atTop = limsup (fun n => a (m+n)) atTop := by
  simpa only [Nat.add_comm m] using (limsup_nat_add a m).symm

end SliceOscillations.UpperLimits
