import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Discrete heat evolution on a finite periodic row. Telescoping an
energy identity gives the squared norm constant 64 directly. A finite
time interval on an infinite row can be placed in a sufficiently
large cycle by finite propagation. Complex fields split into their
real and imaginary coordinates.
-/

noncomputable section

namespace OptimalGrids

open Finset

variable {ι : Type*} (T : Equiv.Perm ι)

def delta (u : ι → ℝ) (j : ι) := u (T j) - u j

def avg (u : ι → ℝ) (j : ι) := (u j + u (T j)) / 2

def accel (u : ι → ℝ) := delta T (delta T u)

def forcing (u v : ι → ℝ) (j : ι) := v j - avg T u j

theorem drift (u : ι → ℝ) (j : ι) :
    avg T (avg T u) j - u (T j) = accel T u j / 4 := by
  unfold avg accel delta
  ring

theorem dissipate (a b : ℝ) :
    ((a+b)/2)^2 + (b-a)^2/4 = (a^2+b^2)/2 := by ring

variable [Fintype ι]

def l2sq (f : ι → ℝ) := ∑ j, (f j)^2

def slope (u : ι → ℝ) := l2sq (avg T (delta T u))

theorem shift_sum (f : ι → ℝ) : ∑ j, f (T j) = ∑ j, f j :=
  Equiv.sum_comp T f

theorem averaging_loss (u : ι → ℝ) :
    l2sq (avg T u) + (1/4)*l2sq (delta T u) = l2sq u := by
  have h : (∑ j, u (T j)^2) = ∑ j, u j^2 := shift_sum T (fun j => u j^2)
  rw [l2sq, l2sq, l2sq, mul_sum, ← sum_add_distrib]
  calc
    _ = ∑ j, ((1/2)*(u j^2 + u (T j)^2)) := by
      refine sum_congr rfl fun j _ => ?_
      unfold avg delta
      ring
    _ = _ := by rw [← mul_sum, sum_add_distrib, h]; ring

theorem gradient_budget (u v : ι → ℝ) :
    l2sq (delta T v) - slope T u ≤
    ∑ j, 2 * (delta T (forcing T u v) j * delta T v j) := by
  rw [l2sq, slope, l2sq, ← sum_sub_distrib]
  refine sum_le_sum fun j _ => ?_
  have he : delta T (forcing T u v) j = delta T v j - avg T (delta T u) j := by
    unfold delta forcing avg
    ring
  rw [he]
  linarith [sq_nonneg (delta T v j - avg T (delta T u) j)]

theorem by_parts (f g : ι → ℝ) :
    (∑ j, 2 * (delta T f j * g j)) =
      ∑ j, -2 * (f (T j) * delta T g j) := by
  have h : (∑ j, f (T j)*g (T j)) = ∑ j, f j*g j :=
    shift_sum T (fun j => f j*g j)
  unfold delta
  simp only [sub_mul, mul_sub, sum_sub_distrib, ← mul_sum]
  linarith

theorem heat_step (u v : ι → ℝ) :
    8*slope T v + l2sq (accel T v) ≤
      8*slope T u + 64*l2sq (forcing T u v) := by
  have h := gradient_budget T u v
  rw [by_parts] at h
  have h₁ : (∑ j, -2 * (forcing T u v (T j) * delta T (delta T v) j)) ≤
      8*l2sq (forcing T u v)+(1/8)*l2sq (accel T v) := by
    have hh : (∑ j, forcing T u v (T j)^2) = l2sq (forcing T u v) :=
      shift_sum T (fun j => forcing T u v j^2)
    rw [← hh, l2sq, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    unfold accel
    linarith [sq_nonneg (8*forcing T u v (T j) + delta T (delta T v) j)]
  have h₂ : slope T v + (1/4)*l2sq (accel T v) = l2sq (delta T v) :=
    averaging_loss T (delta T v)
  linarith

/-- Space-time L² estimate on a finite row with zero initial data.
The output reads the second difference after each forcing step. -/
theorem heat_square (u : ℕ → ι → ℝ) (h₀ : ∀ j, u 0 j = 0) (N : ℕ) :
    (∑ i ∈ range N, l2sq (accel T (u (i+1)))) ≤
      64 * ∑ i ∈ range N, l2sq (forcing T (u i) (u (i+1))) := by
  have hstep (i : ℕ) :
      8*slope T (u (i+1)) - 8*slope T (u i) + l2sq (accel T (u (i+1))) ≤
      64*l2sq (forcing T (u i) (u (i+1))) := by
    linarith [heat_step T (u i) (u (i+1))]
  have h := sum_le_sum (s := range N) fun i _ => hstep i
  rw [sum_add_distrib, sum_range_sub (fun i => 8*slope T (u i)), ← mul_sum] at h
  have hz : slope T (u 0) = 0 := by simp [slope, l2sq, avg, delta, h₀]
  have hn : 0 ≤ slope T (u N) := sum_nonneg fun _ _ => sq_nonneg _
  linarith

end OptimalGrids
