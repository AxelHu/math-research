import PrimeObstruction.Character
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! # Deconcatenation of a word and of a pair of words -/

noncomputable section
namespace PrimeObstruction.Series.Exp

open Finset

abbrev Tests (ι : Type*) := List (ι → ℤ)
abbrev Coeff (ι : Type*) := Tests ι → ℚ
abbrev Kernel (ι : Type*) := Tests ι → Tests ι → ℚ

variable {ι : Type*}

def unit : Coeff ι
  | [] => 1
  | _::_ => 0

def cut (F : Kernel ι) (s : Tests ι) : ℚ :=
  ∑ i ∈ range (s.length+1), F (s.take i) (s.drop i)

@[simp] lemma cut_nil (F : Kernel ι) : cut F [] = F [] [] := by simp [cut]

lemma cut_cons (F : Kernel ι) (x : ι → ℤ) (s : Tests ι) :
    cut F (x::s) = F [] (x::s) + cut (fun l r => F (x::l) r) s := by
  unfold cut
  rw [List.length_cons, sum_range_succ']
  simp [add_comm]

lemma cut_add (F G : Kernel ι) (s : Tests ι) :
    cut (fun l r => F l r + G l r) s = cut F s + cut G s :=
  sum_add_distrib

lemma cut_scale (q : ℚ) (F : Kernel ι) (s : Tests ι) :
    cut (fun l r => q * F l r) s = q * cut F s := by simp [cut, mul_sum]

lemma cut_scale_right (q : ℚ) (F : Kernel ι) (s : Tests ι) :
    cut (fun l r => F l r * q) s = cut F s * q := by simp [cut, sum_mul]

lemma cut_sum {α : Type*} (s : Tests ι) (a : Finset α) (F : α → Kernel ι) :
    cut (fun l r => ∑ i ∈ a, F i l r) s = ∑ i ∈ a, cut (F i) s := by
  simp only [cut]
  rw [sum_comm]

lemma cut_unit (F : Coeff ι) (s : Tests ι) :
    cut (fun l r => unit l * F r) s = F s := by
  cases s with
  | nil => simp [unit]
  | cons x t => rw [cut_cons]; simp [cut, unit]

def conv (P Q : Coeff ι) : Coeff ι := fun s => cut (fun l r => P l * Q r) s

def grid (U V : Kernel ι) : Kernel ι :=
  fun s t => cut (fun l r => cut (fun i j => U l i * V r j) t) s

lemma grid_cons_cons (U V : Kernel ι) (x y : ι → ℤ) (s t : Tests ι) :
    grid U V (x::s) (y::t) = U [] [] * V (x::s) (y::t) +
      cut (fun i j => U [] (y::i) * V (x::s) j) t +
      cut (fun l r => U (x::l) [] * V r (y::t)) s +
      grid (fun l i => U (x::l) (y::i)) V s t := by
  simp only [grid, cut_cons, cut_add]
  ring

lemma grid_cons_left (U V : Kernel ι) (x : ι → ℤ) (s t : Tests ι) :
    grid U V (x::s) t =
      cut (fun i j => U [] i * V (x::s) j) t + grid (fun l i => U (x::l) i) V s t := by
  rw [grid, cut_cons]
  rfl

lemma grid_cons_right (U V : Kernel ι) (y : ι → ℤ) (s t : Tests ι) :
    grid U V s (y::t) =
      cut (fun l r => U l [] * V r (y::t)) s + grid (fun l i => U l (y::i)) V s t := by
  simp only [grid, cut_cons, cut_add]

lemma grid_add (U U' V : Kernel ι) (s t : Tests ι) :
    grid (fun l i => U l i + U' l i) V s t = grid U V s t + grid U' V s t := by
  simp only [grid, add_mul, cut_add]

lemma grid_primitive (P : Coeff ι) (V : Kernel ι) (s t : Tests ι) :
    grid (fun l i => P l * unit i + unit l * P i) V s t =
      cut (fun l r => P l * V r t) s + cut (fun i j => P i * V s j) t := by
  rw [grid_add, grid, grid]
  simp only [mul_assoc, cut_scale, cut_unit]

end PrimeObstruction.Series.Exp
