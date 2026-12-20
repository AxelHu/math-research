import RealMultipliers.Cube

/-! A real rectangular logarithm comparison by cross multiplication.
This avoids a Taylor remainder or an interchange of integrations. -/
noncomputable section
namespace RealMultipliers.CrossRatio

variable {r c P Q X Y : ℝ}

def entry (r d P Q : ℝ) : ℝ := 1 + P * (d + r^2 * Q)

def delta (r c P Q : ℝ) : ℝ :=
  Real.log (entry r c P Q) - Real.log (entry r (r*c) P Q)

def offDiagonal (r d P Q X Y : ℝ) : ℝ :=
  entry r d (P+X) Q * entry r d P (Q+Y)

theorem det (r d P Q X Y : ℝ) :
    entry r d (P+X) (Q+Y) * entry r d P Q =
      offDiagonal r d P Q X Y + r^2*X*Y := by
  unfold offDiagonal entry
  ring

theorem positive {d : ℝ} (hd : 0 ≤ d) (hP : 0 ≤ P) (hQ : 0 ≤ Q) :
    0 < entry r d P Q := by unfold entry; positivity

theorem mixed {d : ℝ} (hd : 0 ≤ d) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    Real.log (entry r d (P+X) (Q+Y)) + Real.log (entry r d P Q) -
      Real.log (entry r d (P+X) Q) - Real.log (entry r d P (Q+Y)) =
      Real.log ((offDiagonal r d P Q X Y + r^2*X*Y) / offDiagonal r d P Q X Y) := by
  have haa := positive (r := r) hd (add_nonneg hP hX) (add_nonneg hQ hY)
  have hab := positive (r := r) hd (add_nonneg hP hX) hQ
  have hba := positive (r := r) hd hP (add_nonneg hQ hY)
  have hbb := positive (r := r) hd hP hQ
  rw [← det, offDiagonal, Real.log_div (mul_pos haa hbb).ne' (mul_pos hab hba).ne',
    Real.log_mul haa.ne' hbb.ne', Real.log_mul hab.ne' hba.ne']
  ring

theorem ratio_lower {u v t : ℝ} (hu : 0 < u) (hv : 0 < v) (ht : 0 ≤ t) :
    t*(v-u)/(v*(u+t)) ≤ Real.log ((u+t)/u) - Real.log ((v+t)/v) := by
  have h1 : 0 < (u+t)/u := by positivity
  have h2 : 0 < (v+t)/v := by positivity
  rw [← Real.log_div h1.ne' h2.ne']
  apply le_trans _ (Real.one_sub_inv_le_log_of_pos (div_pos h1 h2))
  apply le_of_eq
  field_simp
  ring

theorem rectangle (hr : 0 < r) (hc : 0 < c) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    let u := offDiagonal r (r*c) P Q X Y
    let v := offDiagonal r c P Q X Y
    let t := r^2*X*Y
    t*(v-u)/(v*(u+t)) ≤
      delta r c P (Q+Y) + delta r c (P+X) Q - delta r c P Q - delta r c (P+X) (Q+Y) := by
  intro u v t
  have hu : 0 < u := by unfold u offDiagonal entry; positivity
  have hv : 0 < v := by unfold v offDiagonal entry; positivity
  have ht : 0 ≤ t := by unfold t; positivity
  apply (ratio_lower hu hv ht).trans_eq
  unfold u v t delta
  rw [← mixed (mul_pos hr hc).le hP hQ hX hY, ← mixed hc.le hP hQ hX hY]
  ring

end RealMultipliers.CrossRatio
