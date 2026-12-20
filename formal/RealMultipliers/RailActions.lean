import RealMultipliers.Rails

/-! Exact fractional-linear and affine formulas on the two rails,
including the derivative factor which survives after the slopes cancel. -/

noncomputable section
namespace RealMultipliers.Example
open Letter
variable {r b c x P : ℝ} {w : List Letter} {n : ℕ}

theorem Action.prepend_F (A : Parameters r b c) (hx : 0 ≤ x) (hp : 0 < P)
    (h : Action r b c w x (r^n*x/(1+P*x)) (r^n/(1+P*x)^2)) :
    Action r b c (F :: w) x
      (r^(n+1)*x/(1+(P+b*r^n)*x)) (r^(n+1)/(1+(P+b*r^n)*x)^2) := by
  have hr := A.pos
  have hb := A.first
  have he : 1 + b*(r^n*x/(1+P*x)) = (1+(P+b*r^n)*x)/(1+P*x) := by
    field_simp
    ring
  have ht := (action_F A (show 0 ≤ r^n*x/(1+P*x) by positivity)).append h
  rw [he] at ht
  convert ht using 1 <;> rw [pow_succ] <;> field_simp

theorem left_action (A : Parameters r b c) (hx : 0 ≤ x) (ℓ : ℕ) (t : ℕ → Bool) :
    Action r b c (railCode ℓ F t ++ [F]) x
      (r^(ℓ+1)*x/(1+leftSum r b ℓ t*x))
      (r^(ℓ+1)/(1+leftSum r b ℓ t*x)^2) := by
  induction ℓ generalizing t with
  | zero => simpa [railCode, Keys.rail, leftSum] using action_F A hx
  | succ ℓ ih =>
    let u := fun i => t (i+1)
    have h := ih u
    rw [rail_cons, List.cons_append, left_succ]
    split
    · exact Action.prepend_F A hx (left_sum_pos A.pos A.first _ _) h
    · rw [add_zero]
      convert (action_R r b c _).append h using 1 <;> rw [pow_succ r (ℓ+1)] <;>
        unfold u <;> ring

theorem right_action (r b c x : ℝ) (ℓ : ℕ) (t : ℕ → Bool) :
    Action r b c (railCode ℓ G t) x (r^ℓ*x+rightSum r c ℓ t) (r^ℓ) := by
  induction ℓ generalizing t with
  | zero => simpa [railCode, Keys.rail, rightSum] using action_empty r b c x
  | succ ℓ ih =>
    have h := ih (fun i => t (i+1))
    rw [rail_cons, right_succ, pow_succ']
    split
    · convert (action_G r b c _).append h using 1
      ring
    · convert (action_R r b c _).append h using 1
      ring

end RealMultipliers.Example
