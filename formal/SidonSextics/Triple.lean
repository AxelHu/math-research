import SidonSextics.Mean

/-! Quantitative separation between the two derivative increments at a collision. -/

noncomputable section
namespace SidonSextics.Coeff
variable (f : Coeff)
variable {P Q R S : ℝ}

/-- No integrality is needed beyond a unit gap at the top. -/
theorem derivative_gap (tail : f.start ≤ S) (sr : S < R) (rq : R ≤ Q)
    (gap : 1 ≤ P - Q) (e : f.val P - f.val Q = f.val R - f.val S) :
    f.val P - f.val Q ≤ 112 * P^2 * (f.D R - f.D S - f.D P + f.D Q) := by
  let M := (Q+P)/2
  have qm : Q < M := by unfold M; linarith
  have mp : M < P := by unfold M; linarith
  have tq := (tail.trans sr.le).trans rq
  have tm := tq.trans qm.le
  obtain ⟨u,hu,eu⟩ := f.log_secant tail sr
  obtain ⟨v,hv,ev⟩ := f.log_secant tq qm
  obtain ⟨w,hw,ew⟩ := f.log_secant tm mp
  have huq := hu.2.trans_le rq
  have uv := f.G_decrease (tail.trans hu.1.le) (huq.trans hv.1) (hv.2.le.trans mp.le)
  have uw := f.G_decrease (tail.trans hu.1.le) ((huq.trans qm).trans hw.1) hw.2.le
  have b0 : 0 ≤ P^2 * (f.G u - f.G v) := by linarith [huq,hv.1]
  have b1 : 1 ≤ P^2 * (f.G u - f.G w) := by
    have mw : (Q+P)/2 < w := hw.1
    linarith
  have t0 := mul_nonneg (f.increasing tq qm).le b0
  have t1 := mul_le_mul_of_nonneg_left b1 (f.increasing tm mp).le
  have half : f.val P - f.val Q ≤ 112 * (f.val P - f.val M) := by
    have a : P^5 * (P-Q) ≤ 16 * (f.val P - f.val M) := f.half_increment tq (qm.trans mp)
    linarith [(f.increment tq (qm.trans mp)).2]
  have ortho : (f.val P - f.val M) ≤ P^2 * (f.D R - f.D S - f.D P + f.D Q) := by
    rw [← e] at eu
    rw [eu]
    rw [show f.D Q = f.D P - ((f.val P - f.val M) * f.G w +
      (f.val M - f.val Q) * f.G v) by linarith]
    linarith
  linarith

end SidonSextics.Coeff
