import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The actual update on a finite cube. The two gates have a common choice
across coordinates. No symmetry assumption is made on the input law. -/

noncomputable section
namespace BooleanThreshold

open Finset

abbrev Weights (ι : Type*) := Finset ι → ℝ

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def expect (μ : Weights ι) (f : Finset ι → ℝ) : ℝ := ∑ X, μ X * f X

def tensor (μ ν : Weights ι) (f : Finset ι → Finset ι → ℝ) : ℝ :=
  ∑ X, ∑ Y, μ X * ν Y * f X Y

def gate (X Y Z : Finset ι) : ℝ :=
  ((if Z = X ∩ Y then 1 else 0) + (if Z = X ∪ Y then 1 else 0)) / 2

def update (μ : Weights ι) (Z : Finset ι) : ℝ :=
  tensor μ μ (fun X Y => gate X Y Z)

def orbit (μ : Weights ι) : ℕ → Weights ι
  | 0 => μ
  | n+1 => update (orbit μ n)

def hit (A X : Finset ι) : ℝ := if A ∩ X = ∅ then 0 else 1

def excess (μ : Weights ι) (p : ℝ) (A : Finset ι) : ℝ := expect μ (hit A) - p

def active (A X : Finset ι) : ℝ :=
  if A ∩ X = ∅ then 0 else if A ∩ X = A then 0 else 1

def partialMass (μ : Weights ι) (A : Finset ι) : ℝ := expect μ (active A)

/-- Indicator of two nonempty disjoint traces in A. -/
def gap (A X Y : Finset ι) : ℝ :=
  hit A X + hit A Y - (hit A (X ∩ Y) + hit A (X ∪ Y))

def loss (μ ν : Weights ι) (A : Finset ι) : ℝ := tensor μ ν (gap A)

def advance (μ : Weights ι) (p : ℝ) (A : Finset ι) : ℝ :=
  excess μ p A - loss μ μ A / 2

structure Probability (μ : Weights ι) : Prop where
  nonneg : ∀ X, 0 ≤ μ X
  mass : ∑ X, μ X = 1

structure Marginals (μ : Weights ι) (p : ℝ) : Prop extends Probability μ where
  singleton : ∀ i, expect μ (hit {i}) = p

variable {μ ν : Weights ι} {p : ℝ} {A B : Finset ι}

theorem gate_expect (X Y : Finset ι) (f : Finset ι → ℝ) :
    (∑ Z, gate X Y Z * f Z) = (f (X ∩ Y) + f (X ∪ Y)) / 2 := by
  simp only [gate, div_mul_eq_mul_div, add_mul, ite_mul, one_mul, zero_mul]
  simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', mem_univ, if_true]

theorem update_expect (μ : Weights ι) (f : Finset ι → ℝ) :
    expect (update μ) f = tensor μ μ (fun X Y => (f (X ∩ Y) + f (X ∪ Y)) / 2) := by
  unfold expect update tensor
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun X _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun Y _ => ?_
  simp_rw [mul_assoc (μ X * μ Y)]
  rw [← Finset.mul_sum, gate_expect]

theorem Probability.update {μ : Weights ι} (h : Probability μ) :
    Probability (BooleanThreshold.update μ) := by
  constructor
  · intro Z
    apply Finset.sum_nonneg
    intro X _
    apply Finset.sum_nonneg
    intro Y _
    refine mul_nonneg (mul_nonneg (h.nonneg X) (h.nonneg Y)) ?_
    simp only [gate]
    split_ifs <;> norm_num
  · have e := update_expect μ (fun _ => 1)
    have hs : ((1:ℝ)+1)/2 = 1 := by norm_num
    simpa only [expect, tensor, hs, mul_one, ← Finset.mul_sum, h.mass] using e

omit [Fintype ι] in
theorem hit_mono (h : A ⊆ B) (X : Finset ι) : hit A X ≤ hit B X := by
  unfold hit
  by_cases ha : A ∩ X = ∅
  · rw [if_pos ha]
    split <;> norm_num
  · have hb := Finset.nonempty_iff_ne_empty.mp
      ((Finset.nonempty_iff_ne_empty.mpr ha).mono
        (Finset.inter_subset_inter h (Finset.Subset.refl X)))
    rw [if_neg ha, if_neg hb]

omit [Fintype ι] in
theorem gap_trace (A X Y : Finset ι) :
    gap A X Y = active A X * (hit A Y - hit (A ∩ X) Y) := by
  unfold gap active hit
  rw [← inter_assoc, inter_union_distrib_left]
  by_cases hx : A ∩ X = ∅
  · simp [hx]
  · have hn := Finset.nonempty_iff_ne_empty.mp
      ((Finset.nonempty_iff_ne_empty.mpr hx).mono
        (Finset.subset_union_left (s₂ := A ∩ Y)))
    rw [if_neg hx, if_neg hn, if_neg hx]
    by_cases h : A ∩ X = A
    · rw [if_pos h, h]
      ring
    · rw [if_neg h]
      ring

omit [Fintype ι] in
theorem active_bounds (A X : Finset ι) : 0 ≤ active A X ∧ active A X ≤ hit A X := by
  unfold active hit
  split_ifs <;> norm_num

theorem loss_nonneg (hμ : ∀ X, 0 ≤ μ X) (hν : ∀ Y, 0 ≤ ν Y) (A : Finset ι) :
    0 ≤ loss μ ν A := by
  refine Finset.sum_nonneg fun X _ => Finset.sum_nonneg fun Y _ => ?_
  refine mul_nonneg (mul_nonneg (hμ X) (hν Y)) ?_
  rw [gap_trace]
  exact mul_nonneg (active_bounds A X).1
    (sub_nonneg.mpr (hit_mono Finset.inter_subset_left Y))

theorem loss_comm (μ ν : Weights ι) (A : Finset ι) : loss μ ν A = loss ν μ A := by
  unfold loss tensor
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun X _ => Finset.sum_congr rfl fun Y _ => ?_
  unfold gap
  rw [add_comm (hit A Y), inter_comm Y X, union_comm Y X, mul_comm (μ Y)]

end BooleanThreshold
