import BarrierPhase.Taylor

/-!
# A uniform error on frequencies up to twice the fundamental one
-/

namespace BarrierPhase.Step

open Real

noncomputable section

variable {Ω : Type*} [Fintype Ω] (D : Step Ω)

def err (B : ℝ) := 3 * (2*π*B)^3 + 8*π*D.C + 16*D.C^2 + 1

theorem err_pos {B : ℝ} (hb : 1 ≤ B) : 0 < D.err B := by
  have hc := D.C_pos
  have hb' : 0 < B := zero_lt_one.trans_le hb
  unfold err
  positivity

theorem oscillation {B k δ a : ℝ} (hb : 1 ≤ B)
    (hx : ∀ i, |D.X i|+1 ≤ B) (hk : 0 < k)
    (hd : 0 ≤ δ) (hd' : δ ≤ 4*D.C*k^2)
    (ha : 0 ≤ a) (ha' : a ≤ 2*π) (θ : ℝ) :
    |D.Q.avg (fun i ↦ sin (θ + a*k*(D.X i-δ))) -
      ((1 - (a*k)^2/2 * D.Q.avg (fun i ↦ D.X i^2)) * sin θ)| ≤
        (3*(2*π*B)^3 + 8*π*D.C) * k^3 := by
  let f := fun i ↦ sin (θ + a*k*(D.X i-δ))
  let g := fun i ↦ (1-(a*k*D.X i)^2/2) * sin θ + cos θ*(a*k*D.X i)
  have hb' : 0 < B := zero_lt_one.trans_le hb
  have hpt (i : Ω) : |f i - g i| ≤ (3*(2*π*B)^3 + 8*π*D.C) * k^3 := by
    let mid := sin (θ+a*k*D.X i)
    have h₁ : |f i - mid| ≤ 8*π*D.C*k^3 := by
      apply (abs_sin_sub_sin_le _ _).trans
      rw [show θ+a*k*(D.X i-δ)-(θ+a*k*D.X i)=-(a*k*δ) by ring,
        abs_neg,abs_of_nonneg (by positivity : 0 ≤ a*k*δ)]
      calc
        _ ≤ 2*π*k*(4*D.C*k^2) := by gcongr
        _ = _ := by ring
    have h₂ : |mid-g i| ≤ 3*(2*π*B)^3*k^3 := by
      apply (phase_error _ _).trans
      have h : |D.X i| ≤ B := by linarith [hx i]
      calc
        _ ≤ 3*(2*π*k*B)^3 := by
          rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ a*k)]
          gcongr
        _ = _ := by ring
    linarith only [abs_sub_le (f i) mid (g i), h₁,h₂]
  have he : D.Q.avg g =
      (1 - (a*k)^2/2 * D.Q.avg (fun i ↦ D.X i^2)) * sin θ := by
    have eg : g = fun i ↦ sin θ - (sin θ * (a*k)^2/2) * D.X i^2 +
        (cos θ*(a*k)) * D.X i := by
      funext i
      dsimp [g]
      ring
    rw [eg,D.Q.add,D.Q.sub,D.Q.const,D.Q.mul,D.Q.mul,D.center]
    ring
  rw [← he,← D.Q.sub]
  exact D.Q.abs_le hpt

theorem fundamental {B k δ : ℝ} (hb : 1 ≤ B)
    (hx : ∀ i, |D.X i|+1 ≤ B) (hk : 0 < k) (hk' : k ≤ 1)
    (hd : 0 ≤ δ) (hd' : δ ≤ 4*D.C*k^2) (hd'' : δ ≤ 1)
    (θ : ℝ) :
    |D.Q.avg (fun i ↦ sin (θ + π*k*(D.X i-δ))) -
      exp (-δ) * sin θ - (δ-D.C*k^2)*sin θ| ≤ D.err B * k^3 := by
  have he := D.oscillation hb hx hk hd hd' pi_pos.le (by linarith [pi_pos]) θ
  have h₁ : |exp (-δ)-1+δ| ≤ 16*D.C^2*k^3 := by
    have h := abs_exp_sub_one_sub_id_le (x := -δ) (by simpa [abs_of_nonneg hd])
    rw [sub_neg_eq_add,neg_sq] at h
    calc
      _ ≤ (4*D.C*k^2)^2 := h.trans (pow_le_pow_left₀ hd hd' 2)
      _ = 16*D.C^2*k^3*k := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hk'
  have h₂ : |(exp (-δ)-1+δ)*sin θ| ≤ 16*D.C^2*k^3 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)).trans h₁
  rw [abs_le] at he h₂ ⊢
  unfold err C at *
  constructor <;> linarith only [he.1,he.2,h₂.1,h₂.2,show 0 ≤ k^3 by positivity]

end

end BarrierPhase.Step
