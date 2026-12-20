import PlaneGap.Potential

/-! A supermartingale transform restricted to a time interval. -/

noncomputable section

namespace PlaneGap

open Finset Real

variable {A B : Type*} {F : View A B} {x w : ℕ → A → ℝ}

structure Predictable (F : View A B) (w : ℕ → A → ℝ) : Prop where
  visible : ∀ i, F.reads i (w i)
  nonneg : ∀ i a, 0 ≤ w i a
  le_one : ∀ i a, w i a ≤ 1

theorem Predictable.complement (h : Predictable F w) :
    Predictable F (fun i a => 1 - w i a) where
  visible i := fun hab => congrArg (fun u => 1 - u) (h.visible i hab)
  nonneg i a := sub_nonneg.mpr (h.le_one i a)
  le_one i a := sub_le_self _ (h.nonneg i a)

def portion (x w : ℕ → A → ℝ) (l r : ℕ) (a : A) : ℝ :=
  ∑ i ∈ Ico l r, w i a * (x (i+1) a - x i a)

theorem portion_succ (x w : ℕ → A → ℝ) {l r : ℕ} (h : l ≤ r) (a : A) :
    portion x w l (r+1) a = portion x w l r a + w r a * (x (r+1) a - x r a) := by
  unfold portion
  rw [sum_Ico_succ_top h]

theorem portion_total (x w : ℕ → A → ℝ) {l r : ℕ} (h : l ≤ r) (a : A) :
    portion x w l r a + portion x (fun i b => 1 - w i b) l r a = x r a - x l a := by
  unfold portion
  rw [← sum_add_distrib]
  convert sum_Ico_sub (fun i => x i a) h using 1
  apply sum_congr rfl
  intro i _
  ring

theorem portion_reads (hx : ∀ i, F.reads i (x i)) (hw : Predictable F w)
    (l r : ℕ) : F.reads r (portion x w l r) := by
  intro a b hab
  unfold portion
  apply sum_congr rfl
  intro i hi
  have hir := (mem_Ico.mp hi).2
  rw [hw.visible i (F.refines hir.le hab), hx i (F.refines hir.le hab),
      hx (i+1) (F.refines hir hab)]

theorem positive_step (s t : ℝ) :
    max (s + t) 0 ^ 2 ≤ max s 0 ^ 2 + 2 * max s 0 * t + t ^ 2 := by
  have h : max (s+t) 0 ^ 2 ≤ (max s 0 + t) ^ 2 := by
    by_cases hh : s + t ≤ 0
    · rw [max_eq_right hh, zero_pow (by decide : 2 ≠ 0)]
      exact sq_nonneg _
    · rw [max_eq_left (le_of_not_ge hh)]
      exact (sq_le_sq₀ (le_of_not_ge hh)
        ((le_of_not_ge hh).trans (add_le_add_left (le_max_left s 0) t))).2
        (add_le_add_left (le_max_left s 0) t)
  linarith

theorem cut_step (s b t : ℝ) (hb : 0 ≤ b) (hu : b ≤ 1) :
    max (s + b * t) 0 ^ 2 ≤ max s 0 ^ 2 + (2 * max s 0 * b) * t + t ^ 2 := by
  have h := mul_le_mul_of_nonneg_right (show b ^ 2 ≤ 1 by nlinarith) (sq_nonneg t)
  nlinarith [positive_step s (b*t)]

theorem split_square (s t : ℝ) :
    s ^ 2 ≤ max s 0 ^ 2 + 2 * (s+t) ^ 2 + 2 * max t 0 ^ 2 := by
  rcases le_total 0 s with hs|hs
  · rw [max_eq_left hs]
    nlinarith [sq_nonneg (s+t), sq_nonneg (max t 0)]
  · rw [max_eq_right hs]
    rcases le_total 0 t with ht|ht
    · rw [max_eq_left ht]
      nlinarith [sq_nonneg (s+2*t)]
    · rw [max_eq_right ht]
      nlinarith [mul_nonneg_of_nonpos_of_nonpos hs ht, sq_nonneg s, sq_nonneg t]

end PlaneGap
