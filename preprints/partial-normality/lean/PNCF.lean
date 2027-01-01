import PNLaw

/-! # A uniform estimate for absolute characteristic function sums -/

noncomputable section
open Finset
open scoped Classical

namespace Normality

/-- The characteristic functions of successive normalized tails
satisfy exactly this recursion. -/
structure DigitCF (b : ℕ) (a : ℝ) where
  w : ℕ → Law b a
  value : ℕ → ℝ → ℂ
  bound : ∀ l t, ‖value l t‖ ≤ 1
  step : ∀ l t, value l (b*t) = charDigit b (w l).weight t * value (l+1) t

theorem DigitCF.loss {b : ℕ} {a : ℝ} (F : DigitCF b a) (hb : 1 < b)
    (ha : 0 < a) (l : ℕ) (t : ℝ) :
    ‖F.value l (b*t)‖ ≤ major a t * ‖F.value (l+1) t‖ := by
  rw [F.step, norm_mul]
  exact mul_le_mul_of_nonneg_right (pair_bound hb ha (F.w l) t) (norm_nonneg _)

/-- One constant B works for every driver, prefix and moment length.
The function A can incorporate independent perturbations. -/
theorem cf_bound (p : Pair) {a e : ℝ} (ha : 0 < a) (ha' : 2*a ≤ 1)
    (he : 0 < e) :
    ∃ B : ℕ, ∀ (N d : ℕ) (F : DigitCF p.b a) (A : ℕ → ℕ → ℝ),
      (∀ i j, A i j ≤ 1) →
      (∀ i j, A i j = A j i) →
      (∀ i j, j < i → A i j ≤ ‖F.value 0 ((p.gap i j:ℝ) / (p.b:ℝ)^d)‖) →
      ∑ i ∈ range N, ∑ j ∈ range N, A i j ≤
        (N:ℝ)*(N*e + B + 2*(p.b:ℝ)*d) := by
  obtain ⟨D,eq⟩ := shared p.hb ha ha'
  obtain ⟨B,hB⟩ := absolute_bound p D he
  refine ⟨B,fun N d F A u sym h =>
    hB N d (fun l t => ‖F.value l t‖) A F.bound ?_ u sym h⟩
  rw [eq]
  exact F.loss p.hb ha

end Normality
