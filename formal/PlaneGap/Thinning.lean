import PlaneGap.Charge

/-! The branching estimate for all selected levels at once. No child-count
assumption is made at the omitted levels. -/

noncomputable section

namespace PlaneGap

open Finset Real

def mask (s : ℕ → Bool) (j : ℕ) : ℝ := if s j then 1 else 0

def budget (s : ℕ → Bool) (C : ℕ → ℕ) (n : ℕ) : ℝ :=
  ∏ j ∈ range n, if s j then (C j : ℝ) else 1

namespace Law

variable {A B : Type*} [Fintype A] [DecidableEq B]
  (P : Law A) (F : View A B)

def selected (s : ℕ → Bool) (n : ℕ) :=
  portion (P.info F) (fun j _ => mask s j) 0 n

theorem selected_visible (s : ℕ → Bool) (n : ℕ) : F.reads n (P.selected F s n) := by
  apply portion_reads
  · intro j x y h
    rw [info,info,h]
  · constructor
    · exact fun j _ _ _ => rfl
    · intro j _
      unfold mask
      split <;> norm_num
    · intro j _
      unfold mask
      split <;> norm_num

variable [Fintype B]

theorem exponential_cost (hp : ∀ x, 0 < P.p x) (s : ℕ → Bool) (C : ℕ → ℕ)
    (n : ℕ) (T : Finset A)
    (hc : ∀ j, j < n → s j = true → ∀ u, (F.children T j u).card ≤ C j) :
    (∑ x ∈ T, P.p x * exp (P.selected F s n x)) ≤ budget s C n := by
  induction n generalizing T with
  | zero =>
    simp only [selected,portion,Ico_self,sum_empty,exp_zero,mul_one,budget,
      range_zero,prod_empty]
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ T)
      (fun x _ _ => P.nonneg x)).trans_eq P.total
  | succ n ih =>
    have he (x : A) : P.selected F s (n+1) x =
        P.selected F s n x + mask s n * (P.info F (n+1) x - P.info F n x) :=
      portion_succ _ _ (Nat.zero_le n) x
    simp_rw [he]
    rw [budget,prod_range_succ,mul_comm]
    cases h : s n
    · simp only [mask,h,Bool.false_eq_true,if_false,zero_mul,add_zero,one_mul]
      exact ih T fun j hj => hc j (Nat.lt_succ_of_lt hj)
    · simp only [mask,h,if_true,one_mul]
      have hprev := ih (F.cover T n) fun j hj hj' u =>
        (card_le_card (F.children_cover T hj u)).trans
          (hc j (Nat.lt_succ_of_lt hj) hj' u)
      exact (P.selected_cost F hp n T _ (P.selected_visible F s n) _
        (hc n (Nat.lt_succ_self n) h)).trans
        (mul_le_mul_of_nonneg_left hprev (Nat.cast_nonneg _))

end Law

end PlaneGap
