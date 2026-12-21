import CircleLists.Density

/-! The two-weight estimate is independent of concentration or common support. -/

noncomputable section
open Finset
open scoped ComplexConjugate
namespace CircleLists

variable {I X Y : Type*} [Fintype I] [Fintype X]

def energy (w : X → ℝ) (f : X → ℂ) : ℝ := ∑ x, w x * ‖f x‖ ^ 2

theorem energy_nonneg {w : X → ℝ} (hw : ∀ x, 0 ≤ w x) (f : X → ℂ) :
    0 ≤ energy w f := sum_nonneg fun x _ => mul_nonneg (hw x) (sq_nonneg _)

omit [Fintype X] in
/-- The product used to test the line kernel for a pair of frequencies. -/
def pair (f : I → X → ℂ) (i j : I) (x : X) : ℂ :=
  f i x * conj (f j x) / (density f x : ℂ)

omit [Fintype X] in
theorem pair_sq (f : I → X → ℂ) (i j : I) (x : X) :
    ‖pair f i j x‖ ^ 2 =
      (‖f i x‖ ^ 2 * ‖f j x‖ ^ 2) / density f x ^ 2 := by
  simp only [pair, norm_div, norm_mul, Complex.norm_conj, div_pow, mul_pow,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem energy_sum [Nonempty I] (w : X → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hm : ∑ x, w x ≤ 1) (f : I → X → ℂ) :
    ∑ i, ∑ j, energy w (pair f i j) ≤ (Fintype.card I : ℝ) ^ 2 := by
  let a (x : X) (i : I) (j : I) := w x * ‖pair f i j x‖ ^ 2
  have hswap : ∑ i, ∑ j, ∑ x, a x i j = ∑ x, ∑ i, ∑ j, a x i j := by
    rw [sum_comm (f := fun x i => ∑ j, a x i j)]
    exact sum_congr rfl (fun _ _ => sum_comm)
  unfold energy
  rw [hswap]
  calc
    _ ≤ ∑ x, w x * (Fintype.card I : ℝ) ^ 2 := by
      refine sum_le_sum fun x _ => ?_
      simp only [a, pair_sq, ← mul_sum]
      exact mul_le_mul_of_nonneg_left (normalized_sum f x) (hw x)
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_of_le_one_left (sq_nonneg _) hm

theorem common_weights [Nonempty I] [Fintype Y]
    (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (hm : ∑ x, w x ≤ 1)
    (v : Y → ℝ) (hv : ∀ y, 0 ≤ v y) (hn : ∑ y, v y ≤ 1)
    (f : I → X → ℂ) (g : I → Y → ℂ) :
    ∑ i, ∑ j, Real.sqrt (energy w (pair f i j)) *
                 Real.sqrt (energy v (pair g i j)) ≤ (Fintype.card I : ℝ) ^ 2 := by
  let a (z : I × I) := energy w (pair f z.1 z.2)
  let b (z : I × I) := energy v (pair g z.1 z.2)
  have h := Real.sum_sqrt_mul_sqrt_le (f := a) (g := b) univ
    (fun _ => energy_nonneg hw _) (fun _ => energy_nonneg hv _)
  simp only [Fintype.sum_prod_type, a, b] at h
  refine h.trans ?_
  have hx := Real.sqrt_le_sqrt (energy_sum w hw hm f)
  have hy := Real.sqrt_le_sqrt (energy_sum v hv hn g)
  have hab := mul_le_mul hx hy (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [← pow_two, Real.sq_sqrt (sq_nonneg _)] at hab
  exact hab
end CircleLists
