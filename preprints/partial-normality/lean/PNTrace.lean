import PNWave

/-! # Complete words and all their intermediate prefixes -/

noncomputable section
open Finset
open scoped Classical

namespace Normality

def traceSum (x : ℕ → ℂ) (m n : ℕ) := ∑ i ∈ range n, x (m+i)

theorem trace_join (x : ℕ → ℂ) (m n r : ℕ) :
    traceSum x m (n+r) = traceSum x m n + traceSum x (m+n) r := by
  unfold traceSum
  rw [sum_range_add]
  simp only [add_assoc]

def err (x : ℕ → ℂ) (v : ℂ) (m n : ℕ) :=
  traceSum x m n - (n:ℂ)*v

theorem err_join (x : ℕ → ℂ) (v : ℂ) (m n r : ℕ) :
    err x v m (n+r) = err x v m n + err x v (m+n) r := by
  unfold err
  rw [trace_join,Nat.cast_add]
  ring

theorem err_trivial (x : ℕ → ℂ) (v : ℂ) (m n : ℕ)
    (hx : ∀ i, ‖x i‖ ≤ 1) (hv : ‖v‖ ≤ 1) : ‖err x v m n‖ ≤ 2*n := by
  have A : ‖traceSum x m n‖ ≤ (n:ℝ) := by
    apply (norm_sum_le _ _).trans
    simpa using sum_le_card_nsmul (range n) (fun i => ‖x (m+i)‖) (1:ℝ)
      (fun _ _ => hx _)
  rw [err,two_mul]
  refine (norm_sub_le _ _).trans (add_le_add A ?_)
  rw [norm_mul,Complex.norm_natCast]
  exact mul_le_of_le_one_right (Nat.cast_nonneg _) hv

/-- Good complete words give control at every intermediate length. -/
theorem inside (x : ℕ → ℂ) (v : ℂ) {e : ℝ} (he : 0 ≤ e)
    (hx : ∀ i, ‖x i‖ ≤ 1) (hv : ‖v‖ ≤ 1) (m R n : ℕ)
    (h : ∀ j, (j+1)*R ≤ n → ‖err x v (m+j*R) R‖ ≤ R*e)
    (hR : 0 < R) : ‖err x v m n‖ ≤ n*e + 2*R := by
  have many (k : ℕ) (hk : k*R ≤ n) : ‖err x v m (k*R)‖ ≤ ((k*R:ℕ):ℝ)*e := by
    induction k with
    | zero => simp [err,traceSum]
    | succ j ih =>
      have eq := h j hk
      rw [Nat.succ_mul] at hk ⊢
      rw [err_join,Nat.cast_add,add_mul]
      exact (norm_add_le _ _).trans (add_le_add (ih (by omega)) eq)
  have hs := many (n/R) (Nat.div_mul_le_self _ _)
  have id : n/R*R + n%R = n := by rw [Nat.mul_comm, Nat.div_add_mod]
  have sub := err_trivial x v (m+n/R*R) (n%R) hx hv
  calc
    _ = ‖err x v m (n/R*R) + err x v (m+n/R*R) (n%R)‖ := by
      rw [← err_join,id]
    _ ≤ _ := by
      apply (norm_add_le _ _).trans
      apply (add_le_add hs sub).trans
      exact add_le_add (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (Nat.div_mul_le_self _ _)) he)
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.mod_lt n hR).le) (by norm_num))

end Normality
