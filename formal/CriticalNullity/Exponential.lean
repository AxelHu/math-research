import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A conditional first-moment estimate implies exponential integrability
with no penalty in the length of the filtration. The increments can be
dependent and the weights need not add up to one. -/

noncomputable section

namespace CriticalNullity

open Finset

variable {ι : Type*} [Fintype ι]

/-- A row of nonnegative charges. Each charge is known on the partition
at its own time. The bound on remaining charges includes the current one. -/
structure Row (ι : Type*) [Fintype ι] (N : ℕ) (K : ℝ) where
  weight : ι → ℝ
  nonneg : ∀ x, 0 ≤ weight x
  cell : ℕ → ι → ℕ
  refines : ∀ {i j x y}, i ≤ j → j < N → cell j x = cell j y → cell i x = cell i y
  cost : ℕ → ι → ℝ
  pos : ∀ j, j < N → ∀ x, 0 ≤ cost j x
  adapted : ∀ {j x y}, j < N → cell j x = cell j y → cost j x = cost j y
  budget : ∀ j, j < N → ∀ a,
    (∑ x : ι with cell j x = a, weight x * ∑ i ∈ Ico j N, cost i x) ≤
      K * ∑ x : ι with cell j x = a, weight x

lemma exp_step (v d : ℝ) :
    Real.exp (v + d) - Real.exp v ≤ Real.exp (v + d) * d := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-d))
    (Real.exp_nonneg (v + d))
  rw [← Real.exp_add, add_neg_cancel_right] at h
  linarith

namespace Row

variable {N : ℕ} {K : ℝ} (R : Row ι N K)

def paid (j : ℕ) (x : ι) : ℝ := ∑ i ∈ range j, R.cost i x

def due (j : ℕ) (x : ι) : ℝ := ∑ i ∈ Ico j N, R.cost i x

def factor (c : ℝ) (j : ℕ) (x : ι) : ℝ := Real.exp (c * R.paid j x)

/-- Testing by an arbitrary nonnegative function known in the current cell. -/
lemma test (j : ℕ) (hj : j < N) (g : ι → ℝ) (hg : ∀ x, 0 ≤ g x)
    (hcell : ∀ x y, R.cell j x = R.cell j y → g x = g y) :
    ∑ x, R.weight x * (g x * (R.due j x - K)) ≤ 0 := by
  classical
  let s := univ.image (R.cell j)
  have hm : ∀ x ∈ univ, R.cell j x ∈ s := fun x hx => mem_image_of_mem _ hx
  rw [← sum_fiberwise_of_maps_to hm]
  apply sum_nonpos
  intro a ha
  obtain ⟨y, _, rfl⟩ := mem_image.mp ha
  have h := mul_le_mul_of_nonneg_left (R.budget j hj (R.cell j y)) (hg y)
  apply le_trans _ (sub_nonpos.mpr h)
  apply le_of_eq
  rw [mul_sum, mul_sum _ _ K, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro x hx
  rw [hcell x y (mem_filter.mp hx).2]
  unfold due
  ring

lemma paid_cell (j : ℕ) (hj : j < N) {x y : ι} (h : R.cell j x = R.cell j y)
    {k : ℕ} (hk : k ≤ j + 1) : R.paid k x = R.paid k y := by
  apply sum_congr rfl
  intro i hi
  have hi' : i ≤ j := Nat.le_of_lt_succ (lt_of_lt_of_le (mem_range.mp hi) hk)
  exact R.adapted (hi'.trans_lt hj) (R.refines hi' hj h)

def potential (c : ℝ) (j : ℕ) (x : ι) : ℝ :=
  R.factor c j x * (1 + c * (R.due j x - K))

lemma step (c : ℝ) (hc : 0 ≤ c) (j : ℕ) (hj : j < N) :
    (∑ x, R.weight x * R.potential c (j + 1) x) ≤
      ∑ x, R.weight x * R.potential c j x := by
  let g := fun x => c * (R.factor c (j + 1) x - R.factor c j x)
  have hg (x : ι) : 0 ≤ g x := by
    apply mul_nonneg hc
    apply sub_nonneg.mpr
    apply Real.exp_monotone
    apply mul_le_mul_of_nonneg_left _ hc
    simp only [paid, sum_range_succ]
    exact le_add_of_nonneg_right (R.pos j hj x)
  have ha (x y : ι) (h : R.cell j x = R.cell j y) : g x = g y := by
    simp only [g, factor, R.paid_cell j hj h le_rfl,
      R.paid_cell j hj h (Nat.le_succ j)]
  apply sub_nonpos.mp
  rw [← sum_sub_distrib]
  apply le_trans _ (R.test j hj g hg ha)
  apply sum_le_sum
  intro x _
  rw [← mul_sub]
  apply mul_le_mul_of_nonneg_left _ (R.nonneg x)
  have hpaid : R.paid (j + 1) x = R.paid j x + R.cost j x := sum_range_succ _ _
  have hdue : R.due (j + 1) x = R.due j x - R.cost j x := by
    unfold due
    rw [sum_Ico_eq_sub _ (Nat.succ_le_of_lt hj), sum_Ico_eq_sub _ hj.le, sum_range_succ]
    ring
  have he : R.factor c (j + 1) x - R.factor c j x ≤
      R.factor c (j + 1) x * (c * R.cost j x) := by
    unfold factor
    rw [hpaid, mul_add]
    exact exp_step _ _
  simp only [potential, g, hdue]
  linarith

/-- The unconditional estimate, including empty rows and zero-mass cells. -/
theorem exponential (hK : 0 ≤ K) (c : ℝ) (hc : 0 ≤ c) :
    (1 - c * K) * (∑ x, R.weight x * Real.exp (c * R.paid N x)) ≤
      ∑ x, R.weight x := by
  have hmono (j : ℕ) (hj : j ≤ N) :
      (∑ x, R.weight x * R.potential c j x) ≤
        ∑ x, R.weight x * R.potential c 0 x := by
    induction j with
    | zero => exact le_rfl
    | succ j ih => exact (R.step c hc j hj).trans (ih (Nat.le_of_succ_le hj))
  rcases N.eq_zero_or_pos with hN | hN
  · subst N
    -- A zero-length row needs a nonnegative budget for the assertion.
    simp only [paid, range_zero, sum_empty, mul_zero, Real.exp_zero, mul_one]
    exact mul_le_of_le_one_left (sum_nonneg fun x _ => R.nonneg x)
      (sub_le_self _ (mul_nonneg hc hK))
  have ht := R.test 0 hN (fun _ => c) (fun _ => hc) (by intros; rfl)
  apply le_trans _ ((hmono N le_rfl).trans _)
  · rw [mul_sum]
    apply sum_le_sum
    intro x _
    simp only [potential, factor, due, Ico_self, sum_empty]
    exact le_of_eq (by ring)
  · apply sub_nonpos.mp
    rw [← sum_sub_distrib]
    apply le_trans _ ht
    apply sum_le_sum
    intro x _
    simp only [potential, factor, paid, range_zero, sum_empty, mul_zero, Real.exp_zero]
    exact le_of_eq (by ring)

end Row

end CriticalNullity
