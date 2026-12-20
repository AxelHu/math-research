import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

noncomputable section
namespace VariationTests
open Finset Real
open scoped InnerProductSpace

/-! Conditional probabilities on finite fibers of an arbitrary weighted sample.
The fallback on a null fiber may be any probability vector. -/

variable {Ω D Y : Type*} [Fintype Ω] [Fintype D] [Fintype Y]
  [DecidableEq Y] [DecidableEq D]

def cell (w : Ω → ℝ) (y : Ω → Y) (s : Y) : ℝ :=
  ∑ x ∈ univ.filter (fun x => y x = s), w x

def joint (w : Ω → ℝ) (y : Ω → Y) (d : Ω → D) (s : Y) (a : D) : ℝ :=
  ∑ x ∈ (univ.filter (fun x => y x = s)).filter (fun x => d x = a), w x

def onFiber (w : Ω → ℝ) (y : Ω → Y) (d : Ω → D) (u : D → ℝ)
    (s : Y) (a : D) : ℝ :=
  if cell w y s = 0 then u a else joint w y d s a / cell w y s

variable {w : Ω → ℝ} {y : Ω → Y} {d : Ω → D} {u : D → ℝ}

omit [Fintype Y] in
lemma cell_nonneg (hw : ∀ x, 0 ≤ w x) (s : Y) :
    0 ≤ cell w y s := sum_nonneg (fun x _ => hw x)

omit [Fintype Y] in
lemma cell_pos (hw : ∀ x, 0 ≤ w x) {x : Ω} (hx : 0 < w x) :
    0 < cell w y (y x) :=
  lt_of_lt_of_le hx (single_le_sum (f := w) (fun z _ => hw z) (by simp))

omit [Fintype Y] [Fintype D] in
lemma joint_nonneg (hw : ∀ x, 0 ≤ w x) (s : Y) (a : D) :
    0 ≤ joint w y d s a := sum_nonneg (fun x _ => hw x)

omit [Fintype Y] in
lemma sum_joint (w : Ω → ℝ) (y : Ω → Y) (d : Ω → D) (s : Y) :
    ∑ a, joint w y d s a = cell w y s :=
  sum_fiberwise _ _ _

omit [Fintype Y] in
lemma onFiber_sum (su : ∑ a, u a = 1) (s : Y) :
    ∑ a, onFiber w y d u s a = 1 := by
  by_cases h : cell w y s = 0
  · simpa only [onFiber, if_pos h] using su
  simp only [onFiber, if_neg h, ← sum_div, sum_joint, div_self h]

omit [Fintype Y] [Fintype D] in
lemma onFiber_nonneg (hw : ∀ x, 0 ≤ w x) (hu : ∀ a, 0 ≤ u a) (s : Y) (a : D) :
    0 ≤ onFiber w y d u s a := by
  unfold onFiber
  split
  · exact hu _
  · exact div_nonneg (joint_nonneg hw s a) (cell_nonneg hw s)

omit [Fintype Y] in
lemma cell_mul_onFiber (hw : ∀ x, 0 ≤ w x) (s : Y) (a : D) :
    cell w y s * onFiber w y d u s a = joint w y d s a := by
  unfold onFiber
  split
  next he =>
    rw [he, zero_mul]
    have h : joint w y d s a ≤ ∑ e, joint w y d s e :=
      single_le_sum (fun e _ => joint_nonneg hw s e) (mem_univ a)
    rw [sum_joint, he] at h
    exact le_antisymm (joint_nonneg hw s a) h
  next he => exact mul_div_cancel₀ _ he

theorem by_cell (w : Ω → ℝ) (y : Ω → Y) (f : Y → ℝ) :
    ∑ x, w x * f (y x) = ∑ s, cell w y s * f s := by
  rw [← sum_fiberwise univ y (fun x => w x * f (y x))]
  refine sum_congr rfl fun s _ => ?_
  rw [cell, sum_mul]
  exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]

theorem disintegrate (hw : ∀ x, 0 ≤ w x) (y : Ω → Y) (d : Ω → D)
    (u : D → ℝ) (f : Y → D → ℝ) :
    ∑ x, w x * f (y x) (d x) =
      ∑ x, w x * ∑ a, onFiber w y d u (y x) a * f (y x) a := by
  rw [by_cell w y (fun s => ∑ a, onFiber w y d u s a * f s a)]
  rw [← sum_fiberwise univ y (fun x => w x * f (y x) (d x))]
  refine sum_congr rfl fun s _ => ?_
  rw [← sum_fiberwise _ d (fun x => w x * f (y x) (d x)), mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [← mul_assoc, cell_mul_onFiber hw, joint, sum_mul]
  refine sum_congr rfl fun x hx => ?_
  rw [(mem_filter.mp (mem_filter.mp hx).1).2, (mem_filter.mp hx).2]

end VariationTests
