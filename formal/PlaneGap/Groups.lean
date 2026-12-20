import PlaneGap.Transform

/-! The sum over disjoint groups is independent of their number and lengths. -/

noncomputable section

namespace PlaneGap

open Finset Real

/-- The half-open intervals [left i, right i) are listed in order and may have gaps. -/
structure Groups (m : ℕ) where
  left : ℕ → ℕ
  right : ℕ → ℕ
  valid : ∀ i < m, left i ≤ right i
  ordered : ∀ i, i+1 < m → right i ≤ left (i+1)

variable {m : ℕ} {A B : Type*} [Fintype A] {P : Law A} {F : View A B}
  {x w : ℕ → A → ℝ}

theorem Groups.drop (G : Groups m) {f : ℕ → ℝ} (hf : Antitone f) (hn : ∀ i, 0 ≤ f i) :
    ∑ i ∈ range m, (f (G.left i) - f (G.right i)) ≤ f 0 := by
  let start : ℕ → ℕ
    | 0 => 0
    | i+1 => G.right i
  have h (i) (hi : i ∈ range m) : start i ≤ G.left i := by
    cases i with
    | zero => exact Nat.zero_le _
    | succ i => exact G.ordered i (mem_range.mp hi)
  calc
    _ ≤ ∑ i ∈ range m, ((-f (start (i+1))) - (-f (start i))) := by
      apply sum_le_sum
      intro i hi
      change _ ≤ -f (G.right i) - (-f (start i))
      linarith [hf (h i hi)]
    _ = -f (start m) - (-f 0) := sum_range_sub (fun i => -f (start i)) m
    _ ≤ _ := by linarith [hn (start m)]

theorem Super.selected_groups (h : Super P F x) (hx : ∀ i a, 1 ≤ x i a)
    (hw : Predictable F w) (G : Groups m) :
    ∑ i ∈ range m, P.avg (fun a => (portion (logs x) w (G.left i) (G.right i) a) ^ 2) ≤
      160 * Super.potential P x 0 := by
  calc
    _ ≤ ∑ i ∈ range m, 160 * (Super.potential P x (G.left i) -
        Super.potential P x (G.right i)) := by
      apply sum_le_sum
      intro i hi
      exact h.selected_interval hx hw (G.valid i (mem_range.mp hi))
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left
        (G.drop (h.potential_anti hx) (Super.potential_nonneg _ _)) (by norm_num)

end PlaneGap
