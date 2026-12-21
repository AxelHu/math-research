import SeparatedIndicators.PhaseStep

/-! Two strict comparisons for the increase of the normalized phase value. -/

noncomputable section
namespace SeparatedIndicators.Cubic

theorem floor_price {r P : ℝ} (hr : 0 < r) (hs : 2*r^2 = 1)
    (hp : 1/2 ≤ P) (hu : P ≤ r) : 1/2 ≤ P * floorValue r P := by
  have h := mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ P+r-1 by
    linarith only [hp,(phase_bounds hr hs).1])
  have hv := mul_le_mul_of_nonneg_left h (show 0 ≤ 2*r+1 by positivity)
  have e := congrArg (fun z : ℝ => (2*r+1)*z) hs
  unfold floorValue
  linarith only [e,hs,hv]

theorem rise_single {r P Q : ℝ} (hr : 0 < r) (hs : 2*r^2 = 1)
    (hp : 1/2 ≤ P) (hq : P < Q) (hu : Q ≤ r) :
    2*Q^2 < (P+Q)*floorValue r P := by
  have h := mul_pos (sub_pos.mpr hq) (show 0 < P+2*Q-1 by linarith only [hp,hq])
  have hv := mul_pos (show 0 < 2*r+1 by positivity) h
  have e := mul_le_mul_of_nonneg_left ((le_trans hu (floor_le hr hs hu)))
    (show 0 ≤ 2*Q by linarith only [hp,hq])
  unfold floorValue at *
  linarith only [hv,e]

theorem rise_tail {r P Q : ℝ} (hr : 0 < r) (hs : 2*r^2 = 1)
    (hp : 1/2 ≤ P) (hq : P < Q) (hu : Q ≤ r) :
    r*Q < P*((P+Q)*floorValue r P) := by
  have hl := (phase_bounds hr hs).2
  have hQ : 0 < Q := by linarith only [hp,hq]
  have e := mul_le_mul_of_nonneg_left (floor_price hr hs hp (hq.le.trans hu))
    (show 0 ≤ P+Q by linarith only [hp,hq])
  linarith only [e,mul_lt_mul_of_pos_right hl hQ,hl,hu,hp]

theorem rise {r P Q F : ℝ} (hr : 0 < r) (hs : 2*r^2 = 1)
    (hp : 1/2 ≤ P) (hq : P < Q) (hu : Q ≤ r)
    (hf : floorValue r P ≤ F) :
    P^2*F < Q^2*(F-step r P Q) := by
  have hP : 0 < P := by linarith only [hp]
  have hQ := hP.trans hq
  have hF := mul_le_mul_of_nonneg_left hf (show 0 ≤ P+Q by positivity)
  have e : Q^2*step r P Q < (Q-P)*((P+Q)*F) := by
    unfold step
    rcases le_total (2*(Q-P)) (r*(Q-P)/(P*Q)) with h|h
    · rw [max_eq_right h, ← mul_div_assoc, div_lt_iff₀ (mul_pos hP hQ)]
      have g := lt_of_lt_of_le (rise_tail hr hs hp hq hu) (mul_le_mul_of_nonneg_left hF hP.le)
      linarith only [mul_lt_mul_of_pos_right g (mul_pos hQ (sub_pos.mpr hq))]
    · rw [max_eq_left h]
      have g := lt_of_lt_of_le (rise_single hr hs hp hq hu) hF
      linarith only [mul_lt_mul_of_pos_right g (sub_pos.mpr hq)]
  linarith only [e]

end SeparatedIndicators.Cubic
