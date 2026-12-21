import CutOverlaps.IntervalDimension
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Monic

/-! A monic polynomial cannot be small on every point of a
uniform real grid. Its last nonzero forward difference already
gives the required exponential lower bound. -/

noncomputable section
open Set Polynomial
namespace CutOverlaps.Segment

theorem grid_sample (f : ℂ → ℂ) (n : ℕ) (x : ℂ) :
    ∃ i : ℕ, i ≤ n ∧
      ‖((fwdDiff (1:ℂ))^[n] f) x‖ ≤ (2:ℝ)^n * ‖f (x + i)‖ := by
  induction n generalizing x with
  | zero => exact ⟨0,le_rfl,by simp⟩
  | succ n ih =>
    obtain ⟨a,ha,low⟩ := ih x
    obtain ⟨b,hb,high⟩ := ih (x+1)
    rw [Function.iterate_succ_apply',fwdDiff]
    have bound := (norm_sub_le _ _).trans (add_le_add high low)
    rw [pow_succ]
    rcases le_total ‖f (x+1+b)‖ ‖f (x+a)‖ with le | le
    · refine ⟨a,by omega,bound.trans ?_⟩
      have t := mul_le_mul_of_nonneg_left le (by positivity : 0 ≤ (2:ℝ)^n)
      linarith only [t]
    refine ⟨b+1,by omega,bound.trans ?_⟩
    rw [show x+((b+1:ℕ):ℂ) = x+1+b by push_cast; ring]
    have t := mul_le_mul_of_nonneg_left le (by positivity : 0 ≤ (2:ℝ)^n)
    linarith only [t]

theorem factorial_sample (p : ℂ[X]) :
    ∃ i : ℕ, i ≤ p.natDegree ∧ ‖p.leadingCoeff‖ * (p.natDegree.factorial:ℝ) ≤
      (2:ℝ)^p.natDegree * ‖p.eval (i:ℂ)‖ := by
  obtain ⟨i,hi,bound⟩ := grid_sample p.eval p.natDegree 0
  rw [p.fwdDiff_iter_degree_eq_factorial,Pi.smul_apply,smul_eq_mul,norm_mul,zero_add] at bound
  refine ⟨i,hi,?_⟩
  simpa using bound

theorem spaced_sample (p : ℂ[X]) (monic : p.Monic) (u d : ℝ) (positive : 0 < d) :
    ∃ i : ℕ, i ≤ p.natDegree ∧ d^p.natDegree * (p.natDegree.factorial:ℝ) ≤
      (2:ℝ)^p.natDegree * ‖p.eval (Complex.ofReal (u + d*i))‖ := by
  have nz : (d:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr positive.ne'
  let t : ℂ[X] := C (d:ℂ) * X + C (u:ℂ)
  have degree : t.natDegree = 1 := by
    unfold t
    rw [natDegree_add_C,natDegree_C_mul_X _ nz]
  have lead : t.leadingCoeff = (d:ℂ) := by
    unfold t
    rw [leadingCoeff_add_of_degree_lt' (degree_lt_degree
      (by rw [natDegree_C,natDegree_C_mul_X _ nz]; exact Nat.zero_lt_one)),
      leadingCoeff_C_mul_X]
  obtain ⟨i,hi,bound⟩ := factorial_sample (p.comp t)
  rw [natDegree_comp,degree,mul_one] at hi bound
  rw [leadingCoeff_comp (by rw [degree]; exact one_ne_zero),lead,monic.leadingCoeff,
    one_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos positive,eval_comp] at bound
  refine ⟨i,hi,?_⟩
  have e : t.eval (i:ℂ) = Complex.ofReal (u+d*i) := by
    simp only [t,eval_add,eval_mul,eval_C,eval_X,Complex.ofReal_add,Complex.ofReal_mul,
      Complex.ofReal_natCast,add_comm]
  rwa [e] at bound

end CutOverlaps.Segment
