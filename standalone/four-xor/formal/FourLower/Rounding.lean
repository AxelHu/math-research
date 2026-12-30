module

public import FourLower.Twist

@[expose] public section

/-!
# One-site rounding

After fixing the other sites, sum their contributions in each fiber.
Signs can capture the sum of the absolute real parts of these complex
coefficients, or the corresponding sum for imaginary parts. This costs
a factor of two in general. The last site costs nothing for real targets.
-/

noncomputable section

namespace FourLower

open Finset FourAnalysis
open scoped BigOperators ComplexConjugate

variable {X W : Type*}

def Signs (f : W → ℂ) : Prop := ∀ x, f x = 1 ∨ f x = -1

theorem Signs.real {f : W → ℂ} (h : Signs f) (x : W) : conj (f x) = f x := by
  rcases h x with he|he <;> simp [he]

theorem Signs.unit {f : W → ℂ} (h : Signs f) (x : W) : ‖f x‖ = 1 := by
  rcases h x with he|he <;> simp [he]

theorem Signs.bounded {f : W → ℂ} (h : Signs f) : Bounded f := fun x => (h.unit x).le

def chooseSign (r : ℝ) : ℂ := if 0 ≤ r then 1 else -1

theorem choose_signs (f : W → ℝ) : Signs (fun w => chooseSign (f w)) := by
  intro w
  dsimp only [chooseSign]
  split <;> simp

theorem choose_re (z : ℂ) : (chooseSign z.re * z).re = |z.re| := by
  unfold chooseSign
  split
  · rename_i h
    rw [one_mul,abs_of_nonneg h]
  rename_i h
  rw [neg_one_mul,Complex.neg_re,abs_of_neg (lt_of_not_ge h)]

theorem choose_im (z : ℂ) : (chooseSign z.im * z).im = |z.im| := by
  unfold chooseSign
  split
  · rename_i h
    rw [one_mul,abs_of_nonneg h]
  rename_i h
  rw [neg_one_mul,Complex.neg_im,abs_of_neg (lt_of_not_ge h)]

variable [Fintype W]

theorem capture_real (c : W → ℂ) :
    ∃ f : W → ℂ, Signs f ∧ (∑ w, |(c w).re|) ≤ ‖∑ w, f w * c w‖ := by
  refine ⟨_,choose_signs (fun w => (c w).re),?_⟩
  have h := Complex.re_le_norm (∑ w, chooseSign (c w).re * c w)
  simp only [Complex.re_sum,choose_re] at h
  exact h

theorem capture_imaginary (c : W → ℂ) :
    ∃ f : W → ℂ, Signs f ∧ (∑ w, |(c w).im|) ≤ ‖∑ w, f w * c w‖ := by
  refine ⟨_,choose_signs (fun w => (c w).im),?_⟩
  have h := Complex.im_le_norm (∑ w, chooseSign (c w).im * c w)
  simp only [Complex.im_sum,choose_im] at h
  exact h

theorem test_bound (c : W → ℂ) {f : W → ℂ} (hf : Bounded f) :
    ‖∑ w, f w * c w‖ ≤ (∑ w, |(c w).re|) + ∑ w, |(c w).im| := by
  rw [← sum_add_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun w _ => ?_)
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hf w)).trans
    (Complex.norm_le_abs_re_add_abs_im _)

variable [Fintype X]

open scoped Classical in
def fiber (A : X → W) (g : X → ℂ) (w : W) : ℂ := 𝔼 x, if A x = w then g x else 0

theorem fiber_sum (A : X → W) (g : X → ℂ) (f : W → ℂ) :
    (𝔼 x, f (A x) * g x) = ∑ w, f w * fiber A g w := by
  classical
  simp only [fiber, mul_expect, ← expect_sum_comm, mul_ite, mul_zero, sum_ite_eq,
    mem_univ,ite_true]

theorem round_one (A : X → W) (g : X → ℂ) {f : W → ℂ} (hf : Bounded f) :
    ∃ s : W → ℂ, Signs s ∧ ‖𝔼 x, f (A x) * g x‖ ≤ 2 * ‖𝔼 x, s (A x) * g x‖ := by
  obtain ⟨a,ha,hra⟩ := capture_real (fiber A g)
  obtain ⟨b,hb,hib⟩ := capture_imaginary (fiber A g)
  have he := (test_bound _ hf).trans (add_le_add hra hib)
  rcases le_total ‖∑ w, a w * fiber A g w‖ ‖∑ w, b w * fiber A g w‖ with h|h
  · refine ⟨b,hb,?_⟩
    rw [fiber_sum,fiber_sum,two_mul]
    exact he.trans (add_le_add_left h _)
  refine ⟨a,ha,?_⟩
  rw [fiber_sum,fiber_sum,two_mul]
  exact he.trans (add_le_add_right h _)

theorem round_last (A : X → W) (g : X → ℂ) (hg : ∀ x, conj (g x) = g x)
    {f : W → ℂ} (hf : Bounded f) :
    ∃ s : W → ℂ, Signs s ∧ ‖𝔼 x, f (A x) * g x‖ ≤ ‖𝔼 x, s (A x) * g x‖ := by
  classical
  obtain ⟨a,ha,hra⟩ := capture_real (fiber A g)
  have hi (w) : (fiber A g w).im = 0 := by
    have hr : conj (fiber A g w) = fiber A g w := by
      simp only [fiber, mean_conj, apply_ite (conj : ℂ → ℂ), hg, map_zero]
    rw [← Complex.conj_eq_iff_re.mp hr,Complex.ofReal_im]
  refine ⟨a,ha,?_⟩
  rw [fiber_sum,fiber_sum]
  have he := test_bound (fiber A g) hf
  simp only [hi,abs_zero,sum_const_zero,add_zero] at he
  exact he.trans hra

end FourLower
