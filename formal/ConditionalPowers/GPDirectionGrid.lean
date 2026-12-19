import ConditionalPowers.GPWords

/-! A finite set of offsets in one dense rotation orbit.
The offsets depend on the length of the tested block only. -/

noncomputable section
namespace ConditionalPowers.GPDirectionGrid

open GaussianPins GPWords Set Metric

abbrev Index (n : ℕ) := Fin (125^n)
def index {n : ℕ} (j : Index n) : ℝ := j.val

theorem lower {n : ℕ} (j : Index n) : 0 ≤ index j := Nat.cast_nonneg _
theorem upper {n : ℕ} (j : Index n) : index j ≤ scale n := by
  unfold index scale
  exact_mod_cast j.isLt.le

/-- Approximate the direction of the unnormalized vector (M,j), with
absolute error at most one before taking the scalar product. -/
theorem approximate (a : ℂ) (ha : 0 < ‖a‖) :
    ∃ q : ℕ, ‖a - (‖a‖ : ℂ) * (spin q : ℂ)‖ ≤ 1 := by
  have nz : (‖a‖ : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  let w : Circle := ⟨a / (‖a‖ : ℂ), mem_sphere_zero_iff_norm.mpr (by
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg ha.le,div_self ha.ne'])⟩
  have eq : (‖a‖ : ℂ) * (w : ℂ) = a := mul_div_cancel₀ _ nz
  obtain ⟨q,hq⟩ := (tiny.rotation_dense tiny_residue).exists_dist_lt w
    (show 0 < 1 / ‖a‖ by positivity)
  have dist : ‖(w : ℂ) - (spin q : ℂ)‖ < 1 / ‖a‖ := by
    rw [← Complex.dist_eq]
    exact hq
  refine ⟨q,?_⟩
  calc
    _ = ‖(‖a‖ : ℂ) * ((w : ℂ) - (spin q : ℂ))‖ := by rw [mul_sub,eq]
    _ ≤ 1 := by
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg ha.le,mul_comm]
      exact ((lt_div_iff₀ ha).mp dist).le

theorem probe {n : ℕ} (j : Index n) :
    ∃ q : ℕ, ∀ z : ℂ, ‖z‖ ≤ 50 → |scale n * project (spin q) z| ≤ 100 →
      |scale n * z.re - index j * z.im| ≤ 250 := by
  let a : ℂ := ⟨scale n,index j⟩
  have ha : 0 < ‖a‖ := (scale_pos n).trans_le
    ((le_abs_self a.re).trans (Complex.abs_re_le_norm a))
  have size : ‖a‖ ≤ 2 * scale n := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    change |scale n| + |index j| ≤ _
    rw [abs_of_pos (scale_pos n),abs_of_nonneg (lower j)]
    linarith [upper j]
  obtain ⟨q,hq⟩ := approximate a ha
  refine ⟨q,?_⟩
  intro z hz hp
  have err := (Complex.abs_re_le_norm ((a - (‖a‖ : ℂ) * (spin q : ℂ)) * z)).trans
    (by rw [norm_mul]; exact mul_le_mul hq hz (norm_nonneg _) (by norm_num) :
      ‖(a - (‖a‖ : ℂ) * (spin q : ℂ)) * z‖ ≤ (1 : ℝ)*50)
  rw [sub_mul,mul_assoc,Complex.sub_re,Complex.re_ofReal_mul] at err
  have main : |‖a‖ * project (spin q) z| ≤ 200 := by
    rw [abs_mul,abs_of_pos ha]
    rw [abs_mul,abs_of_pos (scale_pos n)] at hp
    nlinarith [mul_le_mul_of_nonneg_right size (abs_nonneg (project (spin q) z))]
  change |(a*z).re| ≤ 250
  change |(a*z).re - ‖a‖ * project (spin q) z| ≤ _ at err
  rw [abs_le] at err main ⊢
  constructor <;> linarith

/-- Two successful tests at a nonzero displacement can only be a
bounded number of indices apart, inversely proportional to its length. -/
theorem diameter {n : ℕ} (j k : Index n) (z : ℂ)
    (hj : |scale n * z.re - index j * z.im| ≤ 250)
    (hk : |scale n * z.re - index k * z.im| ≤ 250) :
    |index j - index k| * ‖z‖ ≤ 1250 := by
  have h := scale_pos n
  have d : |index j - index k| ≤ scale n := by
    rw [abs_le]
    constructor <;> linarith [upper j,upper k,lower j,lower k]
  have y : |index j - index k| * |z.im| ≤ 500 := by
    rw [← abs_mul,abs_le]
    constructor <;> linarith [abs_le.mp hj,abs_le.mp hk]
  have x : scale n * |z.re| ≤ 250 + scale n * |z.im| := by
    calc
      _ = |scale n * z.re| := by rw [abs_mul,abs_of_pos h]
      _ ≤ |scale n * z.re - index j * z.im| + |index j * z.im| := by
        simpa only [sub_add_cancel] using
          abs_add_le (scale n * z.re - index j * z.im) (index j * z.im)
      _ ≤ _ := by
        rw [abs_mul (index j),abs_of_nonneg (lower j)]
        exact add_le_add hj (mul_le_mul_of_nonneg_right (upper j) (abs_nonneg _))
  have zbound : scale n * ‖z‖ ≤ 250 + 2 * scale n * |z.im| := by
    linarith [mul_le_mul_of_nonneg_left (Complex.norm_le_abs_re_add_abs_im z) h.le]
  apply le_of_mul_le_mul_left _ h
  linarith [mul_le_mul_of_nonneg_left zbound (abs_nonneg (index j - index k)),
    mul_le_mul_of_nonneg_left y h.le]

end ConditionalPowers.GPDirectionGrid
