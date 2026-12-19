import AnalyticSpectrum.Entropy

/-! Coarse graining by a map on a finite alphabet and the exact KL loss.
The lifted law keeps the original conditional proportions inside each cell. -/

noncomputable section

namespace AnalyticSpectrum

open Finset Real

variable {I J : Type*} [Fintype I] [DecidableEq J]

def cell (g : I → J) (a : I → ℝ) (j : J) : ℝ :=
  ∑ i ∈ univ.filter (fun i => g i = j), a i

def liftCells (g : I → J) (p : I → ℝ) (B : J → ℝ) (i : I) : ℝ :=
  p i / cell g p (g i) * B (g i)

theorem cell_nonneg (g : I → J) {a : I → ℝ} (ha : ∀ i, 0 ≤ a i) (j : J) :
    0 ≤ cell g a j := sum_nonneg fun i _ => ha i

theorem le_own_cell (g : I → J) {a : I → ℝ} (ha : ∀ i, 0 ≤ a i) (i : I) :
    a i ≤ cell g a (g i) :=
  single_le_sum (fun j _ => ha j) (mem_filter.mpr ⟨mem_univ _, rfl⟩)

variable [Fintype J]

theorem sum_cells_mul (g : I → J) (a : I → ℝ) (f : J → ℝ) :
    ∑ j, cell g a j * f j = ∑ i, a i * f (g i) := by
  simp_rw [cell, sum_mul, sum_filter]
  rw [sum_comm]
  simp

theorem total_cells (g : I → J) (a : I → ℝ) : ∑ j, cell g a j = ∑ i, a i := by
  simpa using sum_cells_mul g a (fun _ => 1)

theorem IsLaw.cells {a : I → ℝ} (ha : IsLaw a) (g : I → J) : IsLaw (cell g a) :=
  ⟨cell_nonneg g ha.nonneg, (total_cells g a).trans ha.total⟩

variable {g : I → J} {a p : I → ℝ} {B : J → ℝ}

omit [Fintype J] in
theorem cell_lift (hH : ∀ j, 0 < cell g p j) (B : J → ℝ) :
    cell g (liftCells g p B) = B := by
  funext j
  let S := univ.filter (fun i => g i = j)
  calc
    cell g (liftCells g p B) j = ∑ i ∈ S, p i / cell g p j * B j := by
      apply sum_congr rfl
      intro i hi
      rw [liftCells, (mem_filter.mp hi).2]
    _ = (∑ i ∈ S, p i) / cell g p j * B j := by simp_rw [div_eq_mul_inv, ← sum_mul]
    _ = B j := by
      change cell g p j / cell g p j * B j = _
      rw [div_self (hH j).ne', one_mul]

theorem IsLaw.lift (hB : IsLaw B) (hp : ∀ i, 0 < p i)
    (hH : ∀ j, 0 < cell g p j) : IsLaw (liftCells g p B) := by
  constructor
  · intro i
    exact mul_nonneg (div_pos (hp i) (hH (g i))).le (hB.nonneg (g i))
  · rw [← total_cells g, cell_lift hH]
    exact hB.total

omit [Fintype J] in
theorem lift_support (ha : ∀ i, 0 ≤ a i) (hp : ∀ i, 0 < p i)
    (hH : ∀ j, 0 < cell g p j) (i : I) (hi : 0 < a i) :
    0 < liftCells g p (cell g a) i :=
  mul_pos (div_pos (hp i) (hH (g i))) (hi.trans_le (le_own_cell g ha i))

/-- Exact data-processing identity. The reference weights need not sum to one. -/
theorem KL_chain (ha : ∀ i, 0 ≤ a i) (hp : ∀ i, 0 < p i)
    (hH : ∀ j, 0 < cell g p j) :
    KL a p = KL (cell g a) (cell g p) + KL a (liftCells g p (cell g a)) := by
  unfold KL
  rw [sum_cells_mul g a (fun j => log (cell g a j / cell g p j)), ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rcases (ha i).eq_or_lt with hi|hi
  · simp [← hi]
  have hA := hi.trans_le (le_own_cell g ha i)
  have hL := lift_support ha hp hH i hi
  rw [log_div hi.ne' (hp i).ne', log_div hA.ne' (hH (g i)).ne',
    log_div hi.ne' hL.ne', liftCells, log_mul (div_pos (hp i) (hH (g i))).ne' hA.ne',
    log_div (hp i).ne' (hH (g i)).ne']
  ring

theorem KL_cells_le (ha : IsLaw a) (hp : ∀ i, 0 < p i)
    (hH : ∀ j, 0 < cell g p j) : KL (cell g a) (cell g p) ≤ KL a p := by
  rw [KL_chain ha.nonneg hp hH]
  exact le_add_of_nonneg_right (KL_nonneg ha ((ha.cells g).lift hp hH)
    (lift_support ha.nonneg hp hH))

theorem KL_cells_eq_iff (ha : IsLaw a) (hp : ∀ i, 0 < p i)
    (hH : ∀ j, 0 < cell g p j) :
    KL a p = KL (cell g a) (cell g p) ↔ a = liftCells g p (cell g a) := by
  rw [KL_chain ha.nonneg hp hH, add_eq_left]
  exact KL_eq_zero_iff ha ((ha.cells g).lift hp hH) (lift_support ha.nonneg hp hH)

end AnalyticSpectrum
