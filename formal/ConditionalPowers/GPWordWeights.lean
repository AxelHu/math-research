import ConditionalPowers.GPWords

/-!
The reciprocal separation cost of a pair of words, truncated at their
length. The diagonal is included. Its average stays bounded because
125 is strictly smaller than the alphabet size 169.
-/

noncomputable section
namespace ConditionalPowers.GPWordWeights

open GPWords GaussianPins Finset

def weight : (n : ℕ) → Word n → Word n → ℕ
  | 0, _, _ => 1
  | n+1, x, y => if x 0 = y 0 then
      125 * weight n (fun i => x i.succ) (fun i => y i.succ) else 1

theorem positive (n : ℕ) (x y : Word n) : 0 < weight n x y := by
  induction n with
  | zero => simp [weight]
  | succ n ih =>
    rw [weight]
    split
    · exact Nat.mul_pos (by decide) (ih _ _)
    exact Nat.one_pos

theorem diagonal (n : ℕ) (x : Word n) : weight n x x = 125^n := by
  induction n with
  | zero => simp [weight]
  | succ n ih =>
    rw [weight,if_pos rfl,ih,pow_succ']

private theorem drop {n : ℕ} (x : Word (n+1)) :
    (fun j => fill x (j+1)) = fill (fun i : Fin n => x i.succ) := by
  funext j
  by_cases h : j < n
  · rw [fill,dif_pos (by omega),fill,dif_pos h]
    rfl
  rw [fill,dif_neg (by omega),fill,dif_neg h]

private theorem factor {n : ℕ} (x y : Word (n+1)) (e : x 0 = y 0) :
    ‖point x - point y‖ =
      (125 : ℝ)⁻¹ * ‖point (fun i : Fin n => x i.succ) - point (fun i : Fin n => y i.succ)‖ := by
  have head : fill x 0 = fill y 0 := by simpa [fill] using e
  simp only [point,sub_sub_sub_cancel_right,← Complex.dist_eq]
  rw [tiny.shift (fill x),tiny.shift (fill y),head,drop,drop,tiny.similarity]
  rfl

theorem separated (n : ℕ) (x y : Word n) (ne : x ≠ y) :
    (1/2 : ℝ) ≤ (weight n x y : ℝ) * ‖point x - point y‖ := by
  induction n with
  | zero => exact (ne (Subsingleton.elim _ _)).elim
  | succ n ih =>
    rw [weight]
    split
    next e =>
      have h : (fun i : Fin n => x i.succ) ≠ (fun i : Fin n => y i.succ) := by
        intro same
        apply ne
        funext i
        refine Fin.cases e (fun k => congrFun same k) i
      rw [factor x y e,Nat.cast_mul,Nat.cast_ofNat]
      exact (ih _ _ h).trans_eq (by ring)
    next e =>
      rw [Nat.cast_one,one_mul]
      exact gap x y e

private theorem first {n : ℕ} (x : Word (n+1)) (u : Word n) :
    (∑ a : Letter, (weight (n+1) x (Fin.cons a u) : ℝ)) ≤
    169 + 125 * (weight n (fun i => x i.succ) u : ℝ) := by
  let W := (weight n (fun i => x i.succ) u : ℝ)
  calc
    _ ≤ ∑ a : Letter, (1 + if x 0 = a then 125 * W else 0) := by
      apply sum_le_sum
      intro a _
      by_cases h : x 0 = a
      · simp [weight,h,W]
      simp [weight,h]
    _ = _ := by simp [sum_add_distrib,Letter,W]

theorem budget (n : ℕ) (x : Word n) :
    (∑ y : Word n, (weight n x y : ℝ)) ≤ 4 * (169 : ℝ)^n := by
  induction n with
  | zero => simp [weight,Word]
  | succ n ih =>
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Letter))
      (fun y => (weight (n+1) x y : ℝ)), Fintype.sum_prod_type, sum_comm]
    calc
      _ ≤ ∑ u : Word n, (169 + 125 * (weight n (fun i => x i.succ) u : ℝ)) :=
        sum_le_sum fun u _ => first x u
      _ ≤ _ := by
        rw [sum_add_distrib,sum_const,card_univ,GPWords.size,nsmul_eq_mul,
          Nat.cast_pow,Nat.cast_ofNat,← mul_sum,pow_succ]
        linarith [ih (fun i => x i.succ),pow_pos (show (0 : ℝ) < 169 by norm_num) n]

end ConditionalPowers.GPWordWeights
