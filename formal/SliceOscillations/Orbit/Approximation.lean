import SliceOscillations.Spectrum.FourierBohr

/-! Continuous angular approximations can be clipped to the entire
observed range. Their mean absolute error is arbitrarily small on all long prefixes. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Orbit.Approximation

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Distribution Spectrum Polynomials Averages.Maximal

def clip (M x : ℝ) := min M (max 0 x)

theorem distance {a M : ℝ} (h : a ∈ Icc 0 M) (z : ℂ) : |a - clip M z.re| ≤ ‖(a:ℂ) - z‖ := by
  have u := Complex.abs_re_le_norm ((a:ℂ)-z)
  rw [Complex.sub_re,Complex.ofReal_re] at u
  apply le_trans _ u
  unfold clip
  rcases le_total z.re 0 with q|q
  · rw [max_eq_left q,min_eq_right (h.1.trans h.2),sub_zero,abs_of_nonneg h.1,
      abs_of_nonneg (sub_nonneg.mpr (q.trans h.1))]
    linarith
  rw [max_eq_right q]
  rcases le_total z.re M with b|b
  · rw [min_eq_right b]
  rw [min_eq_left b,abs_of_nonpos (sub_nonpos.mpr h.2),
    abs_of_nonpos (sub_nonpos.mpr (h.2.trans b))]
  linarith

def observed (x : Torus) (g : Torus → ℝ) (n : ℕ) := g (x+n • Rotation.shift)

def error (a : ℕ → ℝ) (x : Torus) (g : Torus → ℝ) (n : ℕ) := |a n - observed x g n|

theorem estimate {a : ℕ → ℝ} {x : Torus} {M : ℝ} (h : ∀ n, a n ∈ Icc 0 M)
    (l : WindowLaw.Law (e x) a) {δ : ℝ} (p : 0 < δ) :
    ∃ g : Torus → ℝ, Continuous g ∧ (∀ t, g t ∈ Icc 0 M) ∧
      ∀ᶠ n in atTop, avg (error a x g) n < δ := by
  obtain ⟨s,b⟩ := (Polynomials.small.eventually
    (gt_mem_nhds (by positivity : 0 < δ^2 / 4))).exists
  let g := fun t => clip M (poly s t).re
  have c : Continuous g :=
    continuous_const.min (continuous_const.max (Complex.continuous_re.comp (poly s).continuous))
  refine ⟨g,c,fun t => ⟨le_min ((h 0).1.trans (h 0).2) (le_max_left _ _),min_le_left _ _⟩,?_⟩
  have q : ∀ n, error a x g n ≤ δ/2 + (2/δ) * diff a x s n := by
    intro n
    apply le_trans (distance (h n) (poly s (x+n • Rotation.shift)))
    unfold diff
    let v := ‖(a n:ℂ) - poly s (x+n • Rotation.shift)‖
    change v ≤ δ/2 + 2/δ * v^2
    field_simp
    nlinarith [sq_nonneg (2*v-δ),sq_nonneg δ]
  filter_upwards [eventually_gt_atTop 0,(empirical l s).eventually (gt_mem_nhds b)] with n hn d
  apply lt_of_le_of_lt (AverageBound.affine q hn)
  have u := mul_lt_mul_of_pos_left d (by positivity : 0 < 2/δ)
  exact lt_of_lt_of_eq (add_lt_add_right u (δ/2)) (by field_simp; ring)

end SliceOscillations.Orbit.Approximation
