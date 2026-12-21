import CutOverlaps.LagSchedules

/-! Average the diagonal exactly and use the two-position
inclusion bound only for strictly later rows. -/

noncomputable section
open Finset
namespace CutOverlaps.Lags.Schedule

variable {Ω : Type*} [Fintype Ω] {N n m : ℕ} (q : Schedule Ω N n m)
    {C : ℕ → ℕ → ℝ} {B : ℝ}

theorem one_pair (nn : ∀ i j, 0 ≤ C i j) (i j : ℕ) (lt : i < j) :
    (∑ u, q.prob u * (if i ∈ q.starts u ∧ j ∈ q.starts u then C i j else 0)) ≤
      1/((n:ℝ)*n) * C i j := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (q.sparse i j lt) (nn i j))
  rw [sum_mul]
  exact sum_le_sum fun u _ => by split <;> simp

theorem off_mean (nn : ∀ i j, 0 ≤ C i j)
    (rows : ∀ i, ∑ j ∈ later (range N) i, C i j ≤ B*((n:ℝ)*n))
    (pos : 0 < n) :
    (∑ u, q.prob u * off N (q.starts u) C) ≤ (N:ℝ)*B := by
  unfold off
  simp_rw [mul_sum]
  rw [sum_comm]
  refine le_trans (b := ∑ _ ∈ range N, B) (sum_le_sum ?_) (by simp)
  intro i _
  rw [sum_comm]
  refine (sum_le_sum fun j hj => q.one_pair nn i j (mem_filter.mp hj).2).trans ?_
  rw [←mul_sum]
  refine (mul_le_mul_of_nonneg_left (rows i) (by positivity : 0 ≤ 1/((n:ℝ)*n))).trans_eq ?_
  field_simp

theorem mean (nn : ∀ i j, 0 ≤ C i j) (diag : ∀ i, C i i ≤ n)
    (rows : ∀ i, ∑ j ∈ later (range N) i, C i j ≤ B*((n:ℝ)*n))
    (pos : 0 < n) :
    (∑ u, q.prob u * crowd (q.starts u) C) ≤ (m:ℝ)*n + N*B := by
  have split (u) := separate (q.inside u) C
  simp_rw [split,mul_add]
  rw [sum_add_distrib]
  refine add_le_add ?_ (q.off_mean nn rows pos)
  calc
    _ ≤ ∑ u, q.prob u * ((m:ℝ)*n) := by
      refine sum_le_sum ?_
      intro u _
      apply mul_le_mul_of_nonneg_left _ (q.nn u)
      simpa only [sum_const,q.size,nsmul_eq_mul] using
        (sum_le_sum (s := q.starts u) (fun i _ => diag i))
    _ = _ := by rw [←sum_mul,q.total,one_mul]

end CutOverlaps.Lags.Schedule
