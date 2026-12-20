import ChainOptima.Obstruction.Scores
import ChainOptima.Exterior
import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! Realization of the weights as genuine finite positive measures,
including a bound on the entire countable sum. -/

noncomputable section
namespace ChainOptima.Obstruction

open SharpChain SharpChain.Sample MeasureTheory Node
open scoped ENNReal

variable {a b c : ℝ} {μ : Measure Node}

def law (a b c : ℝ) : Measure Node :=
  Measure.sum (fun x : Node => ENNReal.ofReal (weight a b c x) • Measure.dirac x)

def Realizes (μ : Measure Node) (a b c : ℝ) : Prop :=
  ∀ x, atom μ x = weight a b c x

theorem Legal.finite (h : Legal a b c) : IsFiniteMeasure (law a b c) := by
  constructor
  rw [law,Measure.sum_apply _ MeasurableSet.univ,ENNReal.tsum_eq_iSup_sum' cover cover_all]
  apply lt_of_le_of_lt (b := ENNReal.ofReal (a+b+(b+c)+(a+c))) _ ENNReal.ofReal_lt_top
  apply iSup_le
  intro n
  simp only [Measure.smul_apply,smul_eq_mul,Measure.dirac_apply_of_mem (Set.mem_univ _),mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => h x)]
  exact ENNReal.ofReal_le_ofReal (h.cover_bound n)

theorem Legal.realizes (h : Legal a b c) : Realizes (law a b c) a b c := by
  intro x
  unfold atom
  rw [measureReal_def,law,Measure.sum_apply _ (measurableSet_singleton x),tsum_eq_single x]
  · rw [Measure.smul_apply,smul_eq_mul,Measure.dirac_apply_of_mem (Set.mem_singleton x),
      mul_one,ENNReal.toReal_ofReal (h x)]
  intro y hy
  simp [Measure.smul_apply,hy]

theorem Realizes.legal (h : Realizes μ a b c) : Legal a b c := by
  intro x
  rw [← h x]
  exact measureReal_nonneg

variable [IsFiniteMeasure μ]

theorem Realizes.prefix (h : Realizes μ a b c) (n : ℕ) :
    μ.real (prefixSet n) = a + b * (1 - r n) := by
  rw [real_atoms,← prefix_sum]
  exact Finset.sum_congr rfl (fun x _ => h x)

theorem Realizes.on_branch (h : Realizes μ a b c) (n : ℕ) :
    μ.real (branch n) = score a b c n := by
  rw [real_atoms,← branch_sum]
  exact Finset.sum_congr rfl (fun x _ => h x)

theorem Realizes.prefix_upper (h : Realizes μ a b c) (n : ℕ) :
    μ.real (prefixSet n) ≤ a+b := by
  rw [h.prefix]
  exact add_le_add le_rfl (mul_le_of_le_one_right h.legal.spine_nonneg (sub_le_self _ (r_pos n).le))

end ChainOptima.Obstruction
