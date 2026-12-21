import BarrierPhase.Wave

/-!
# Choosing two widths at bounded distance from the critical width
-/

namespace BarrierPhase

open Real Filter

noncomputable section

def drift (C W : ℝ) := C/W^2

theorem shifted_width {C W J L s : ℝ}
    (hc : 0 < C) (hw : 0 < W) (hj : 0 < J)
    (hjl : 8*J ≤ L) (hlw : 2*L ≤ W) (hs : |s| = 1) :
    let w := W+s*L
    W/2 ≤ w ∧ w ≤ 2*W ∧ 2*J ≤ w ∧
    drift C W ≤ 4*C*(w⁻¹)^2 ∧
    4*C*J*(w⁻¹)^3 ≤ s*(drift C W - C*(w⁻¹)^2) := by
  let w := W+s*L
  have hl : 0 < L := by linarith
  have hb := abs_le.mp hs.le
  have h₁ : W/2 ≤ w := by
    unfold w
    linarith [mul_le_mul_of_nonneg_right hb.1 hl.le]
  have h₂ : w ≤ 2*W := by
    unfold w
    linarith [mul_le_mul_of_nonneg_right hb.2 hl.le]
  have hp : 0 < w := by linarith
  have h₃ : s*(w-W) = L := by
    have he : s^2 = 1 := by rw [← sq_abs,hs,one_pow]
    unfold w
    calc
      _ = s^2 * L := by ring
      _ = _ := by rw [he,one_mul]
  refine ⟨h₁,h₂,show 2*J ≤ w by linarith,?_,?_⟩
  · change drift C W ≤ 4*C*w⁻¹^2
    rw [drift]
    field_simp
    nlinarith [pow_le_pow_left₀ hp.le h₂ 2]
  · have hh : 4*J*W^2 ≤ L*(w+W)*w := by
      calc
        _ = (8*J)*W*(W/2) := by ring
        _ ≤ L*(w+W)*w := by gcongr; linarith
    change 4*C*J*w⁻¹^3 ≤ s*(drift C W - C*w⁻¹^2)
    calc
      _ ≤ C*(L*(w+W)*w)/(W^2*w^3) := by
        field_simp
        linarith
      _ = _ := by
        rw [← h₃,drift]
        field_simp
        ring

namespace Step

variable {Ω : Type*} [Fintype Ω] (D : Step Ω)

structure Margins (J L W : ℝ) : Prop where
  wide : 0 < W
  slow : drift D.C W ≤ 1
  signs : ∀ s : ℝ, |s| = 1 →
    let w := W+s*L
    W/2 ≤ w ∧ 2*J ≤ w ∧ ∀ x : ℝ, 0 ≤ sin (π*w⁻¹*x) →
      drift D.C W + (w⁻¹)^2 ≤
        s*(D.Q.avg (fun i ↦ wave w⁻¹ (s*J) (x+D.X i-drift D.C W)) -
          exp (-(drift D.C W))*wave w⁻¹ (s*J) x)

theorem margins : ∃ J L : ℝ, 0 < J ∧ 0 < L ∧ ∀ᶠ W in atTop, D.Margins J L W := by
  obtain ⟨B,hb,hx⟩ := D.bounded
  let J := (4*D.C + 1 + 2*D.err B)/(2*D.C)
  have hc := D.C_pos
  have he := D.err_pos hb
  have hj : 0 < J := by unfold J; positivity
  have hJe : 2*D.C*J-2*D.err B = 4*D.C+1 := by
    unfold J
    field_simp
    ring
  refine ⟨J,8*J,hj,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℝ),eventually_ge_atTop D.C,
    eventually_ge_atTop (2*(8*J))] with W hw hcW hJW
  have hp : 0 < W := by linarith
  have hd : drift D.C W ≤ 1 := by
    rw [drift,div_le_iff₀ (by positivity)]
    nlinarith
  refine ⟨hp,hd,?_⟩
  intro s hs
  obtain ⟨h₁,_,h₃,h₄,h₅⟩ := shifted_width hc hp hj (L := 8*J) le_rfl hJW hs
  let w := W+s*(8*J)
  have hw' : 1 ≤ w := by change W/2 ≤ w at h₁; linarith
  have hw0 : 0 < w := zero_lt_one.trans_le hw'
  refine ⟨h₁,h₃,?_⟩
  intro x hsin
  have hjk : J * w⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv,div_le_iff₀ hw0]
    change 2*J ≤ w at h₃
    linarith
  have h := D.wave_margin hb hx (inv_pos.mpr hw0) (inv_le_one_of_one_le₀ hw') hj.le hjk
    (show 0 ≤ drift D.C W by unfold drift; positivity) h₄ hd hs h₅ hsin
  rw [hJe] at h
  apply le_trans _ h
  unfold w
  linarith

end Step

end

end BarrierPhase
