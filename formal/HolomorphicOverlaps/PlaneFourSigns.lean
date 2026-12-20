import HolomorphicOverlaps.PlaneLaw

/-!
# Four concrete comparison labels and disks in an arbitrary small ball
-/

noncomputable section
namespace HolomorphicOverlaps.Four
open Metric

abbrev Label := Bool × Bool

def inverse (i : Label) : Label := (!i.1, i.2)

def positive (j : Bool) : Label := (false, j)

lemma ports : Ports inverse positive := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨i, j⟩
    simp [inverse]
  · rintro ⟨i, j⟩
    cases i <;> simp [inverse]
  · have hh : side inverse positive = id := by
      funext ⟨i, j⟩
      cases i <;> rfl
    rw [hh]
    exact Function.injective_id

def offset (j : Label) : ℤ := if j.1 then (if j.2 then 3 else 1) else
  (if j.2 then -1 else -3)

private lemma bound : ∀ i, |offset i| ≤ 3 := by decide

private lemma split : ∀ i j, i ≠ j → 2 ≤ |offset i - offset j| := by decide

def row (r : ℝ) : Layout Label where
  center i := (((r/4) * (offset i : ℝ) : ℝ) : ℂ)
  radius _ := r/8

theorem room {r : ℝ} (hr : 0 < r) : (row r).Room 0 r 0 := by
  have hs : 0 < r/4 := by positivity
  refine ⟨fun _ => by simp only [row]; positivity, ?_, ?_⟩
  · intro i x hx
    have hb : |(offset i : ℝ)| ≤ 3 := by exact_mod_cast bound i
    have hc : dist ((row r).center i) 0 ≤ (r/4) * 3 := by
      simp only [row, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
        abs_mul, abs_of_pos hs]
      exact mul_le_mul_of_nonneg_left hb hs.le
    have hx' : dist x ((row r).center i) ≤ r/8 + 0 := mem_closedBall.mp hx
    rw [mem_ball]
    linarith [dist_triangle x ((row r).center i) 0]
  · intro i j hij
    apply (disjoint_closedBall_closedBall_iff (by simp only [row]; positivity)
      (by simp only [row]; positivity)).mpr
    have hm : 2 ≤ |(offset i : ℝ) - (offset j : ℝ)| := by exact_mod_cast split i j hij
    simp only [row, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_pos hs]
    linarith [mul_le_mul_of_nonneg_left hm hs.le]

end HolomorphicOverlaps.Four
