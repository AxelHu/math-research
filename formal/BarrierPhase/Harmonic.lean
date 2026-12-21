import BarrierPhase.Moments

/-!
# The squared sine

The leading correction is positive at both endpoints. A change in
width will offset its sign change towards the middle.
-/

namespace BarrierPhase.Step

open Real

noncomputable section

variable {Ω : Type*} [Fintype Ω] (D : Step Ω)

theorem squared_sine {B k δ : ℝ} (hb : 1 ≤ B)
    (hx : ∀ i, |D.X i|+1 ≤ B) (hk : 0 < k)
    (hd : 0 ≤ δ) (hd' : δ ≤ 4*D.C*k^2) (θ : ℝ) :
    |D.Q.avg (fun i ↦ sin (θ + π*k*(D.X i-δ))^2) - sin θ ^ 2 -
      2*D.C*k^2*(1-2*sin θ ^ 2)| ≤ D.err B * k^3 := by
  have he := D.oscillation hb hx hk hd hd' (a := 2*π)
    (by positivity) le_rfl (2*θ+π/2)
  have hc (x : ℝ) : sin (2*x+π/2) = 1-2*sin x^2 := by
    rw [sin_add_pi_div_two]
    linarith [sin_sq_eq_half_sub x]
  have hs (i : Ω) :
      sin (2*θ+π/2+2*π*k*(D.X i-δ)) = 1-2*sin (θ+π*k*(D.X i-δ))^2 := by
    rw [show 2*θ+π/2+2*π*k*(D.X i-δ)=2*(θ+π*k*(D.X i-δ))+π/2 by ring,hc]
  simp_rw [hs] at he
  rw [D.Q.sub,D.Q.const,D.Q.mul,hc] at he
  have h := D.C_pos
  have hb' : 0 < B := zero_lt_one.trans_le hb
  have h₁ : (3*(2*π*B)^3+8*π*D.C)*k^3 ≤ 2*(D.err B*k^3) := by
    unfold err
    linarith only [show 0 ≤ (3*(2*π*B)^3+8*π*D.C)*k^3 by positivity,
      show 0 ≤ 16*D.C^2*k^3 by positivity,show 0 ≤ k^3 by positivity]
  rw [abs_le] at he ⊢
  unfold C at *
  constructor <;> linarith only [he.1,he.2,h₁]

end

end BarrierPhase.Step
