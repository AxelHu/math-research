import RealMultipliers.CrossRatio

/-! A uniform lower bound on the gain from one mask. -/
noncomputable section
namespace RealMultipliers.CrossRatio

variable {r b c P Q X Y d : ℝ}

theorem entry_range (hr : 0 < r) (hs : r < 1) (hd : 0 ≤ d) (hd' : d ≤ 1-r)
    (hP : 0 ≤ P) (hp : P ≤ 1) (hQ : 0 ≤ Q) (hq : Q ≤ 1) :
    1 ≤ entry r d P Q ∧ entry r d P Q ≤ 2 := by
  have hr' : r^2 * Q ≤ r := (mul_le_of_le_one_right (sq_nonneg r) hq).trans
    (by nlinarith)
  have h1 : d + r^2 * Q ≤ 1 := by linarith
  exact ⟨le_add_of_nonneg_right (by positivity), by
    unfold entry; linarith [mul_le_one₀ hp (by positivity : 0 ≤ d + r^2*Q) h1]⟩

theorem product_increase {u v s t z : ℝ} (hu : 1 ≤ u) (hs : 1 ≤ s)
    (h1 : z ≤ v-u) (h2 : z ≤ t-s) (hz : 0 ≤ z) : 2*z ≤ v*t - u*s := by
  have ht : 1 ≤ t := by linarith
  have h3 : z ≤ (v-u)*t := by nlinarith
  have h4 : z ≤ u*(t-s) := by nlinarith
  linarith

theorem entry_increase (hs : r < 1) (hc : 0 < c) (hb : b ≤ P) :
    b*(1-r)*c ≤ entry r c P Q - entry r (r*c) P Q := by
  have hd := sub_pos.mpr hs
  calc
    _ ≤ P*(1-r)*c := by gcongr
    _ = _ := by unfold entry; ring

theorem lower (hr : 0 < r) (hs : r < 1) (hb : 0 < b) (hc : 0 < c) (hc' : c ≤ 1-r)
    (hP : b ≤ P) (hQ : 0 ≤ Q) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hp : P+X ≤ 1) (hq : Q+Y ≤ 1) :
    (b*(1-r)*c/8) * (r^2*X*Y) ≤
      delta r c P (Q+Y) + delta r c (P+X) Q - delta r c P Q - delta r c (P+X) (Q+Y) := by
  let u := offDiagonal r (r*c) P Q X Y
  let v := offDiagonal r c P Q X Y
  let t := r^2*X*Y
  have hP' := hb.le.trans hP
  have hq' : Q ≤ 1 := by linarith
  have hp' : P ≤ 1 := by linarith
  have hd := sub_pos.mpr hs
  have hd' : r*c ≤ 1-r := (mul_le_of_le_one_left hc.le hs.le).trans hc'
  have hu : 0 < u := by unfold u offDiagonal entry; positivity
  have hv : 0 < v := by unfold v offDiagonal entry; positivity
  have ht : 0 ≤ t := by unfold t; positivity
  have h1 := fun {P Q : ℝ} => entry_range (P := P) (Q := Q) hr hs (mul_pos hr hc).le hd'
  have h2 := fun {P Q : ℝ} => entry_range (P := P) (Q := Q) hr hs hc.le hc'
  have h3 := h1 (add_nonneg hP' hX) hp hQ hq'
  have h4 := h1 hP' hp' (add_nonneg hQ hY) hq
  have hdif : 2*(b*(1-r)*c) ≤ v-u :=
    product_increase h3.1 h4.1
      (entry_increase hs hc (hP.trans (le_add_of_nonneg_right hX)))
      (entry_increase hs hc hP) (by positivity)
  have hv' : v ≤ 2*2 := mul_le_mul (h2 (add_nonneg hP' hX) hp hQ hq').2
    (h2 hP' hp' (add_nonneg hQ hY) hq).2 (positive hc.le hP' (add_nonneg hQ hY)).le
    (by norm_num)
  have hu' : u+t ≤ 2*2 := by
    unfold u t
    rw [← det]
    exact mul_le_mul (h1 (add_nonneg hP' hX) hp (add_nonneg hQ hY) hq).2
      (h1 hP' hp' hQ hq').2 (positive (mul_pos hr hc).le hP' hQ).le (by norm_num)
  have hden : v*(u+t) ≤ 16 := (mul_le_mul hv' hu' (by positivity) (by norm_num)).trans
    (by norm_num)
  apply le_trans _ (rectangle hr hc hP' hQ hX hY)
  change (b*(1-r)*c/8)*t ≤ t*(v-u)/(v*(u+t))
  rw [le_div_iff₀ (by positivity)]
  apply (mul_le_mul_of_nonneg_left hden (by positivity)).trans
  linarith [mul_le_mul_of_nonneg_left hdif ht]

end RealMultipliers.CrossRatio
