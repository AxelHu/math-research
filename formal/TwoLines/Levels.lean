import TwoLines.Fixed

/-!
# A two-point orthogonal projection

Only backwards access is needed to make the chart real-valued.
Every nonempty set satisfying the full invariance equation then
attains both levels, with no compactness hypothesis.
-/

namespace TwoLines

noncomputable section

variable {N : ℕ} {K : Set ℂ}

theorem invEq.preimage (hi : invEq N K) {z : ℂ} (hz : z ∈ K) :
    ∃ i : Letter N, ∃ x ∈ K, f i x = z :=
  Set.mem_iUnion.mp ((show K = _ from hi) ▸ hz)

theorem invEq.mapsTo (hi : invEq N K) (i : Letter N) : Set.MapsTo (f i) K K := by
  intro z hz
  exact (show K = _ from hi).symm ▸
    (Set.mem_iUnion.mpr ⟨i, Set.mem_image_of_mem (f i) hz⟩ :
      f i z ∈ ⋃ j : Letter N, f j '' K)

variable [NeZero N]

theorem H_im_iterate_bound (hK : K ⊆ box) (hi : invEq N K) (n : ℕ) {z : ℂ}
    (hz : z ∈ K) : |(H z).im| ≤ (1/2)^n * 8 := by
  induction n generalizing z with
  | zero =>
    rw [pow_zero, one_mul]
    exact (Complex.abs_im_le_norm _).trans (H_norm_box (hK hz)).le
  | succ n ih =>
    obtain ⟨i, x, hx, rfl⟩ := hi.preimage hz
    calc
      _ ≤ 1/2 * |(H x).im| := H_f_im_le i (hK hx)
      _ ≤ 1/2 * ((1/2)^n * 8) :=
        mul_le_mul_of_nonneg_left (ih hx) (by norm_num)
      _ = (1/2)^(n+1) * 8 := by rw [pow_succ', mul_assoc]

theorem H_real_on (hK : K ⊆ box) (hi : invEq N K) {z : ℂ} (hz : z ∈ K) :
    (H z).im = 0 := by
  by_contra hne
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one
    (div_pos (abs_pos.mpr hne) (by norm_num : (0 : ℝ) < 8))
    (by norm_num : (1 : ℝ)/2 < 1)
  exact (not_lt_of_ge (H_im_iterate_bound hK hi n hz))
    ((lt_div_iff₀ (by norm_num : (0 : ℝ) < 8)).mp hn)

theorem f_im_of_H_real (i : Letter N) {z : ℂ} (hz : z ∈ box) (hr : (H z).im = 0) :
    (f i z).im = height i := by
  have he : H z = ((H z).re : ℂ) := by
    exact Complex.ext (by simp) (by simp [hr])
  have hv : (value i z).im = 0 := by
    unfold value
    rw [he, T_ofReal, ← Complex.ofReal_mul, Complex.ofReal_im]
  have hlog : (Complex.log (value i z)).im = 0 := by
    rw [Complex.log_im]
    exact Complex.arg_eq_zero_iff.mpr ⟨(value_re_pos i hz).le, hv⟩
  rw [f, Complex.add_im, Complex.div_ofNat_im, hlog]
  simp

theorem f_im_on (hK : K ⊆ box) (hi : invEq N K) (i : Letter N) {z : ℂ}
    (hz : z ∈ K) : (f i z).im = height i :=
  f_im_of_H_real i (hK hz) (H_real_on hK hi hz)

@[simp] theorem height_plus (N : ℕ) [NeZero N] : height (plus N) = Real.pi/4 := by
  simp [height, sign, plus]

@[simp] theorem height_minus (N : ℕ) [NeZero N] : height (minus N) = -(Real.pi/4) := by
  simp [height, sign, minus, neg_div]

theorem two_levels (hK : K ⊆ box) (hi : invEq N K) (hne : K.Nonempty) :
    Complex.im '' K = {Real.pi/4, -(Real.pi/4)} := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨i, x, hx, rfl⟩ := hi.preimage hz
    rw [f_im_on hK hi i hx, height]
    rcases sign_cases i with h | h <;> simp [h, neg_div]
  · obtain ⟨z, hz⟩ := hne
    rintro (rfl | h)
    · exact ⟨f (plus N) z, hi.mapsTo _ hz, (f_im_on hK hi _ hz).trans (height_plus N)⟩
    · have hy : y = -(Real.pi/4) := h
      exact ⟨f (minus N) z, hi.mapsTo _ hz,
        (f_im_on hK hi _ hz).trans ((height_minus N).trans hy.symm)⟩

end
end TwoLines
