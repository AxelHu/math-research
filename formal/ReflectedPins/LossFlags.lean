import ReflectedPins.PaidMass

/-! Explicit bad-column accounting before and after changing the order of summation. -/

noncomputable section
open Finset Real
open scoped Classical

namespace ReflectedPins

open Shear

namespace Rows

open Threshold

variable {n p b u v a j N K : ℕ} {q E δ ε T : ℝ} (R : Rows n p q E)

variable {d w : ℝ}


def lost (T : ℝ) (u : ℕ) := ∑ b ∈ R.lastRows, (if u ∈ R.poor b T then (1:ℝ) else 0)

theorem indicator_bound (A B : Finset ℕ) :
    (∑ i ∈ A, if i ∈ B then (1:ℝ) else 0) ≤ B.card := by
  rw [sum_boole]
  exact Nat.cast_le.mpr (card_le_card (fun _ h => (mem_filter.mp h).2))

theorem lost_nn (u : ℕ) (T : ℝ) : 0 ≤ R.lost T u :=
  sum_nonneg (fun _ _ => by split <;> norm_num)

theorem total_lost (hi : R.Integral) (hT : 0 < T) (h : 2*E*n/T ≤ w*n) (hw : 0 ≤ w) :
    (∑ u ∈ R.S, R.lost T u) ≤ (R.S.card:ℝ)*(w*n) := by
  unfold lost
  rw [sum_comm]
  have hb : ∀ b ∈ R.lastRows, (∑ u ∈ R.S, if u ∈ R.poor b T then (1:ℝ) else 0) ≤ w*n :=
    fun b hb => (indicator_bound _ _).trans ((R.bad_count hi (R.lastRows_sub hb) hT).trans h)
  apply (sum_le_sum hb).trans
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card R.lastRows_sub)) (by positivity)

theorem lost_or_fails {i : ℕ} (hb : b ∈ R.S) :
    (if u < b then (1:ℝ) else 0) ≤ R.score b u i+
      (if u ∈ R.poor b T then (1:ℝ) else 0)+
      (if b ∈ R.fails u T (q*point i) then (1:ℝ) else 0) := by
  have h : u < b → u ∉ R.poor b T → ¬q*(1-point i) ≤ R.c b u →
      b ∈ R.fails u T (q*point i) := by
    intro hu h' he
    have ht : R.bill b u ≤ T := le_of_not_gt fun hl =>
      h' (mem_filter.mpr ⟨mem_range.mpr hu,hl⟩)
    exact mem_filter.mpr ⟨hb,hu,ht,by linarith only [he]⟩
  unfold score tick
  by_cases h1 : u < b
  · by_cases h2 : u ∈ R.poor b T
    · simp only [if_pos h1,if_pos h2]
      split_ifs <;> norm_num
    by_cases h3 : q*(1-point i) ≤ R.c b u
    · simp only [if_pos h1,if_neg h2,if_pos h3]
      split_ifs <;> norm_num
    simp only [if_pos h1,if_neg h2,if_neg h3,if_pos (h h1 h2 h3)]
    norm_num
  simp only [if_neg h1]
  split_ifs <;> norm_num

theorem uncovered (hu : u ∈ R.S) (T : ℝ) (i : ℕ) :
    ((min (later R.S u) (quota R.S.card) : ℕ) : ℝ) ≤
      (∑ b ∈ R.lastRows, R.score b u i)+R.lost T u+
        (R.fails u T (q*point i)).card := by
  have h := sum_le_sum (s:=R.lastRows) (fun b hb => R.lost_or_fails
    (i:=i) (u:=u) (T:=T) (R.lastRows_sub hb))
  rw [sum_boole,sum_add_distrib,sum_add_distrib] at h
  have he : (R.lastRows.filter (u < ·)).card = min (later R.S u) (quota R.S.card) :=
    recent_later _ hu (quota_le _)
  rw [he] at h
  exact h.trans (add_le_add le_rfl (indicator_bound _ _))

end Rows

end ReflectedPins
