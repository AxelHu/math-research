import BarrierPhase.Clipping

/-!
# The gain covers the quadratic loss within a family

The explicit exponential correction uses strict convexity at the
centered displacement law. The bound B only appears in the choice
of constants, independently of the width.
-/

namespace BarrierPhase

open Real

noncomputable section

def reward (w A b r x : ℝ) :=
  clipped w A b x - r*(exp (-x)*clipped w A b x^2)

namespace Step

variable {Ω : Type*} [Fintype Ω] (D : Step Ω)

def M := D.Q.avg (fun i ↦ exp (-(D.X i)/2))

structure Lower (w A b B r δ : ℝ) : Prop where
  wide : 0 < w
  amp : 2*|A| ≤ w
  pad : 2*B ≤ w
  bound : ∀ i, |D.X i|+1 ≤ B
  move : 0 ≤ δ
  slow : δ ≤ 1
  pos : 0 ≤ b
  small : b ≤ 1
  tilt : b*exp (B/2) ≤ 1
  cost : 0 ≤ r
  pay : r*(1024*exp (B/2)) ≤ b*(D.M-1)
  gain : ∀ x : ℝ, 0 ≤ x → x ≤ w →
    exp (-δ)*profile w A x + δ ≤ D.Q.avg (fun i ↦ profile w A (x+D.X i-δ))

variable {D} {w A b B r δ x : ℝ}

private theorem Lower.point (H : D.Lower w A b B r δ)
    (hx : 0 ≤ x) (hx' : x ≤ w) (i : Ω) :
    profile w A (x+D.X i-δ) - b + (b*exp (-x/2))*exp (-(D.X i)/2)
      - b*(D.M-1)*exp (-x/2) ≤ reward w A b r (x+D.X i-δ) := by
  let z := x+D.X i-δ
  have hb := abs_le.mp (show |D.X i| ≤ B-1 by linarith [H.bound i])
  have hz : x-B ≤ z := by unfold z; linarith [hb.1,H.slow]
  have hz' : z ≤ x+B := by unfold z; linarith [hb.2,H.move]
  have e₁ : exp (-x/2)*exp (-(D.X i)/2) ≤ exp (-z/2) := by
    rw [← exp_add,exp_le_exp]
    unfold z
    linarith [H.move]
  have e₂ : exp (-z/2) ≤ exp (B/2)*exp (-x/2) := by
    rw [← exp_add,exp_le_exp]
    linarith
  have hp := clip_dominates H.wide H.amp H.pos H.tilt H.pad
    (show -B ≤ z by linarith) (show z ≤ w+B by linarith)
  have hq : r*(exp (-z)*clipped w A b z^2) ≤ b*(D.M-1)*exp (-x/2) := by
    calc
      _ ≤ r*(1024*exp (-z/2)) :=
        mul_le_mul_of_nonneg_left (clip_square H.wide H.amp H.pos z) H.cost
      _ ≤ r*(1024*(exp (B/2)*exp (-x/2))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e₂ (by norm_num)) H.cost
      _ = r*(1024*exp (B/2))*exp (-x/2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right H.pay (exp_pos _).le
  unfold raw at hp
  unfold reward
  apply sub_le_sub _ hq
  change profile w A z - b + _ ≤ clipped w A b z
  linarith [mul_le_mul_of_nonneg_left e₁ H.pos]

theorem Lower.corrected (H : D.Lower w A b B r δ)
    (h : 0 < clipped w A b x) :
    exp (-δ)*clipped w A b x ≤ D.Q.avg (fun i ↦ reward w A b r (x+D.X i-δ)) := by
  obtain ⟨hx,hx',hr⟩ := clipped_pos h
  have h₁ := D.Q.mono (H.point hx hx')
  rw [D.Q.sub,D.Q.const,D.Q.add,D.Q.mul,D.Q.sub,D.Q.const] at h₁
  change D.Q.avg (fun i ↦ profile w A (x+D.X i-δ)) - b + b*exp (-x/2)*D.M -
    b*(D.M-1)*exp (-x/2) ≤ _ at h₁
  have h₂ : b*(1-exp (-δ)) ≤ δ := by
    linarith [mul_le_of_le_one_left (sub_nonneg.mpr
      (exp_le_one_iff.mpr (neg_nonpos.mpr H.move))) H.small, add_one_le_exp (-δ)]
  have h₃ := mul_le_of_le_one_right
    (mul_nonneg H.pos (exp_pos (-x/2)).le) (exp_le_one_iff.mpr (neg_nonpos.mpr H.move))
  rw [hr,raw]
  linarith only [h₁,h₂,h₃,H.gain x hx hx']

end Step

end

end BarrierPhase
