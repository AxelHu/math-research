import PlaneGap.Law

/-! Product laws and exchange of arbitrary coordinates between two samples. -/

noncomputable section

namespace PlaneGap

open Finset

namespace Law

variable {A B : Type*} [Fintype A] [Fintype B]

def pair (P : Law A) (Q : Law B) : Law (A × B) where
  p z := P.p z.1 * Q.p z.2
  nonneg z := mul_nonneg (P.nonneg _) (Q.nonneg _)
  total := by
    rw [Fintype.sum_prod_type]
    simp only [← mul_sum, Q.total, mul_one, P.total]

theorem avg_pair (P : Law A) (Q : Law B) (f : A × B → ℝ) :
    (P.pair Q).avg f = P.avg (fun a => Q.avg (fun b => f (a,b))) := by
  unfold avg pair
  rw [Fintype.sum_prod_type]
  simp only [mul_sum, mul_assoc]

theorem avg_mul_right (P : Law A) (c : ℝ) (f : A → ℝ) :
    P.avg (fun a => f a * c) = P.avg f * c := by
  simp only [avg, ← mul_assoc, sum_mul]

variable {I : Type*} [DecidableEq I] [Fintype I]

def joint (d : I → Law A) : Law (I → A) where
  p x := ∏ i, (d i).p (x i)
  nonneg x := prod_nonneg fun _ _ => (d _).nonneg _
  total := by
    rw [← Fintype.prod_sum (fun i => (d i).p)]
    simp only [Law.total, prod_const_one]

end Law

variable {I A : Type*} [DecidableEq I]

def mix (s : Finset I) (x y : I → A) (i : I) : A :=
  if i ∈ s then y i else x i

def swap (s : Finset I) (z : (I → A) × (I → A)) :
    (I → A) × (I → A) := (mix s z.1 z.2, mix s z.2 z.1)

theorem swap_twice (s : Finset I) (z : (I → A) × (I → A)) :
    swap s (swap s z) = z := by
  apply Prod.ext <;> funext i <;> by_cases hi : i ∈ s <;> simp [swap, mix, hi]

def swapEquiv (s : Finset I) : ((I → A) × (I → A)) ≃ ((I → A) × (I → A)) where
  toFun := swap s
  invFun := swap s
  left_inv := swap_twice s
  right_inv := swap_twice s

theorem mix_other {s : Finset I} {i : I} (hi : i ∉ s) (x y : I → A) :
    mix s (mix {i} x y) (mix {i} y x) = mix (insert i s) x y := by
  funext j
  by_cases h : j = i
  · subst j
    simp [mix,hi]
  · simp [mix,h]

theorem mix_insert {s : Finset I} {i : I} (hi : i ∉ s) (x y : I → A) :
    mix (insert i s) (mix {i} x y) (mix {i} y x) = mix s x y := by
  funext j
  by_cases h : j = i
  · subst j
    simp [mix,hi]
  · simp [mix,h]

variable [Fintype I] [Fintype A]

theorem exchange_mass (d : I → Law A) (s : Finset I) (z : (I → A) × (I → A)) :
    ((Law.joint d).pair (Law.joint d)).p (swap s z) =
      ((Law.joint d).pair (Law.joint d)).p z := by
  simp only [Law.pair, Law.joint, swap, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  by_cases hi : i ∈ s <;> simp [mix, hi, mul_comm]

theorem exchange (d : I → Law A) (s : Finset I)
    (f : ((I → A) × (I → A)) → ℝ) :
    ((Law.joint d).pair (Law.joint d)).avg (fun z => f (swap s z)) =
      ((Law.joint d).pair (Law.joint d)).avg f := by
  apply Fintype.sum_equiv (swapEquiv s)
  intro z
  change _ = ((Law.joint d).pair (Law.joint d)).p (swap s z) * f (swap s z)
  rw [exchange_mass]

end PlaneGap
