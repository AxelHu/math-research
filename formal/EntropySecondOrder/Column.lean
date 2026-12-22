import EntropySecondOrder.Signal
import EntropySecondOrder.Triangle

/-!
# The total cost decreases under simultaneous extraction of columns

Include the degree-zero term in the retained energy. This is equivalent
to centering all competitors before the least-squares comparison.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Real Finset Filter
open scoped RealInnerProductSpace Topology
open EntropyIncrements.Gauss EntropyIncrements.Gauss.Chaos

namespace EntropySecondOrder
open Normal Modes

namespace Signal
variable {Ω : Type*} [Fintype Ω] (S : Signal Ω)

open EntropyIncrements.Gauss.Correlated

def cost (d : ℕ) (r : ℝ) (F : Ω → H) := S.pair F F - (1-r)*S.kept d F

theorem cost_nonneg (d : ℕ) {r : ℝ} (hr : 0 ≤ r) (F : Ω → H) : 0 ≤ S.cost d r F := by
  have hh : 0 ≤ S.kept d F := sum_nonneg (fun _ _ => sq_nonneg _)
  unfold cost
  linarith only [S.kept_bound d F,mul_nonneg hr hh]

def column (B : Pair) (l : ℕ) (F : Ω → H) := fun i => part B l (F i)

theorem column_coeff (B : Pair) (k l : ℕ) (F : Ω → H) :
    S.coeff (column B l F) k = Normal.weight B k l * S.coeff F (k+l) := by
  simp only [S.coeff_sum,column,part_mode,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem column_energy (B : Pair) (L : Finset ℕ) (F : Ω → H) :
    ∑ l ∈ L, S.pair (column B l F) (column B l F) ≤ S.pair F F := by
  unfold pair column
  rw [sum_comm]
  apply sum_le_sum
  intro i _
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (part_bessel B L (F i)) (S.pos i).le

theorem column_kept (B : Pair) (d : ℕ) (F : Ω → H) :
    S.kept d F ≤ ∑ l ∈ range (d+2), S.kept d (column B l F) := by
  simp only [kept,S.column_coeff]
  exact square_retains B (d+1) (S.coeff F)

theorem column_cost (B : Pair) (d : ℕ) {r : ℝ} (hr : r ≤ 1) (F : Ω → H) :
    ∑ l ∈ range (d+2), S.cost d r (column B l F) ≤ S.cost d r F := by
  unfold cost
  rw [sum_sub_distrib,← mul_sum]
  exact sub_le_sub (S.column_energy B _ F)
    (mul_le_mul_of_nonneg_left (S.column_kept B d F) (sub_nonneg.mpr hr))

theorem part_cost (B : Pair) (d : ℕ) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (F : Ω → H) :
    ∑ i : I d, S.cost d r (column B i.val F) ≤ S.cost d r F := by
  rw [Fin.sum_univ_eq_sum_range (fun j => S.cost d r (column B j F)) (d+1)]
  have h := S.column_cost B d hr' F
  rw [sum_range_succ] at h
  exact le_trans (le_add_of_nonneg_right (S.cost_nonneg _ hr _)) h

end Signal
end EntropySecondOrder
