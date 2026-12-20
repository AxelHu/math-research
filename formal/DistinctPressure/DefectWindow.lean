import DistinctPressure.DefectJoin
import Mathlib.Tactic.FieldSimp

/-! Choosing the short entropy gap and attaching the integrated tail.
The arguments of A and B are logarithmic precision parameters. -/

noncomputable section
namespace DistinctPressure.Defect

/-- The jth test uses h = 32^(j+1) n. The interval from h/8 to 2h
is entirely before the corresponding interval for the next j. -/
def resolution (n j : ℕ) : ℝ := (32 : ℝ) ^ (j+1) * n

theorem resolution_next (n j : ℕ) : resolution n (j+1) = 32 * resolution n j := by
  unfold resolution
  rw [pow_succ (32 : ℝ) (j+1)]
  ring

theorem resolution_nonneg (n j : ℕ) : 0 ≤ resolution n j := by
  unfold resolution
  positivity

theorem resolution_ge (n j : ℕ) : (n : ℝ) ≤ resolution n j := by
  have h := one_le_pow₀ (show (1 : ℝ) ≤ 32 by norm_num) (n := j+1)
  exact le_mul_of_one_le_left (Nat.cast_nonneg _) h

theorem windows_ordered (n j : ℕ) :
    2 * resolution n j ≤ resolution n (j+1) / 8 := by
  rw [resolution_next]
  linarith only [resolution_nonneg n j]

/-- A finite pigeonhole argument on entropy increments. Neither a gap
hypothesis nor the value of a favorable index is needed. -/
theorem short_window {n J : ℕ} {M δ H : ℝ} {B : ℝ → ℝ}
    (hn : 0 < n) (hsize : H ≤ M * n) (hcount : M < δ * J)
    (hmono : Monotone B) (hB : ∀ t, 0 ≤ B t ∧ B t ≤ H) :
    ∃ j < J, B (2 * resolution n j) - B (resolution n j / 8) ≤ δ * n := by
  by_contra! h
  have hacc : ∀ j : ℕ, j ≤ J → δ * j * n ≤ B (resolution n j / 8) := by
    intro j
    induction j with
    | zero =>
      intro _
      simpa using (hB (resolution n 0 / 8)).1
    | succ j ih =>
      intro hj
      have hprev := ih (Nat.le_of_succ_le hj)
      have hgap := h j hj
      have hnext := hmono (windows_ordered n j)
      rw [Nat.cast_succ]
      linarith only [hprev, hgap, hnext]
  have ht := mul_lt_mul_of_pos_right hcount (Nat.cast_pos.mpr hn : (0 : ℝ) < n)
  exact ht.not_ge ((hacc J le_rfl).trans ((hB _).2.trans hsize))

theorem tail_remainder {C e R h : ℝ} {n : ℕ} (hC : 0 ≤ C)
    (hn : 0 < n) (hh : (n : ℝ) ≤ h) :
    4*C/(3*h^2) + e*R ≤ 4*C/(3*(n : ℝ)^2) + e*R := by
  apply add_le_add_left
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg n) hh 2) (by norm_num))

variable {x : Reading} {Q T : Packet} {n m : ℕ} {D H L K ε δ ξ : ℝ}

theorem LocalTests.enlarge (hx : LocalTests x Q T n m D L K ε δ ξ)
    {u : ℝ} (hu : 0 ≤ u) :
    LocalTests {x with error := x.error + u} Q T n m D L K ε δ ξ where
  error_nonneg := add_nonneg hx.error_nonneg hu
  width_budget := hx.width_budget
  coarse_nonneg := hx.coarse_nonneg
  coarse_le_middle := hx.coarse_le_middle
  middle_le_high := hx.middle_le_high
  label_gain := hx.label_gain.trans (add_le_add_right (le_add_of_nonneg_right hu) _)
  label_loss := hx.label_loss.trans (add_le_add_right (le_add_of_nonneg_right hu) _)
  middle_test := hx.middle_test.trans (add_le_add_right (le_add_of_nonneg_right hu) _)
  chain := hx.chain
  partial_le := hx.partial_le
  cost := hx.cost.trans (add_le_add_right (le_add_of_nonneg_right hu) _)

/-- The tail interface is deliberately scalar. The same observation at
h/2 appears in both tests. Only the specified finite list of tests is
needed for the middle estimate. -/
structure ScaleTests (A B : ℝ → ℝ) (x : ℕ → Reading)
    (Q T : Packet) (n m J : ℕ) (D H L K ε δ ξ C e R : ℝ) : Prop where
  profile : Monotone B
  range : ∀ t, 0 ≤ B t ∧ B t ≤ H
  constant_nonneg : 0 ≤ C
  error_nonneg : 0 ≤ e * R
  test : ∀ j < J, LocalTests (x j) Q T n m D L K ε δ ξ
  middle : ∀ j < J, (x j).middle = B (resolution n j / 8)
  high : ∀ j < J, (x j).high = B (2 * resolution n j)
  observed : ∀ j < J, (x j).partialInfo = A (resolution n j / 2)
  tail : ∀ h : ℝ, (n : ℝ) ≤ h →
    H - B (2*h) ≤ (1+2*ξ) * (T.information - A (h/2)) + 4*C/(3*h^2) + e*R

/-- The full bill for one test window. The deterministic tail remainder
is bounded at the original n, independently of the chosen j. -/
theorem ScaleTests.choose {A B : ℝ → ℝ} {r : ℕ → Reading} {J : ℕ}
    {M C e R : ℝ} (h : ScaleTests A B r Q T n m J D H L K ε δ ξ C e R)
    (hn : 0 < n) (hsize : H ≤ M * n) (hcount : M < δ * J) :
    ∃ j < J, ∃ y : Reading, Bounds y Q T n m D H L K ε δ ξ ∧
      y.error = (r j).error + (4*C/(3*(n : ℝ)^2) + e*R) := by
  obtain ⟨j, hj, hgap⟩ := short_window hn hsize hcount h.profile h.range
  have hC := h.constant_nonneg
  have hnonneg := add_nonneg
    (show 0 ≤ 4*C/(3*(n : ℝ)^2) by positivity) h.error_nonneg
  refine ⟨j, hj, _, ⟨(h.test j hj).enlarge hnonneg, ?_, ?_⟩, rfl⟩
  · change (r j).high - (r j).middle ≤ _
    rw [h.high j hj, h.middle j hj]
    exact hgap
  · have hr := tail_remainder (e := e) (R := R) hC hn (resolution_ge n j)
    have ht := h.tail (resolution n j) (resolution_ge n j)
    change H - (r j).high ≤ (1+2*ξ) * (T.information - (r j).partialInfo) +
      ((r j).error + (4*C/(3*(n : ℝ)^2) + e*R))
    rw [h.high j hj, h.observed j hj]
    linarith only [hr, ht, (h.test j hj).error_nonneg]

end DistinctPressure.Defect
