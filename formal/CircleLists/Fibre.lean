import CircleLists.Total

/-! Orthogonality within a frequency. Only one of the two witness
systems needs to be orthogonal. -/
noncomputable section
open Finset
open scoped ComplexConjugate
namespace CircleLists

variable {I X Y Z : Type*} [Fintype I] [Fintype Z]

/-- One cannot drop the density divisor term by term because the
cross terms can have either sign. The whole form is nonnegative. -/
theorem cell_drop (m : I → ℕ) (F : I → Z → ℂ)
    {w d : Z → ℝ} (hw : ∀ z, 0 ≤ w z) (hd : ∀ z, 1 ≤ d z) :
    ∑ i, ∑ j, ∑ z, w z / d z *
      (sameCell m i j * (F i z * conj (F j z)).re) ≤
    ∑ i, ∑ j, ∑ z, w z *
      (sameCell m i j * (F i z * conj (F j z)).re) := by
  have hsum (a : Z → ℝ) :
      ∑ i, ∑ j, ∑ z, a z * (sameCell m i j * (F i z * conj (F j z)).re) =
      ∑ z, a z * form (sameCell m) (fun i => F i z) := by
    simp only [form, mul_sum]
    rw [sum_comm (s := univ (α := Z))]
    exact sum_congr rfl fun _ _ => sum_comm
  rw [hsum (fun z => w z / d z), hsum w]
  exact sum_le_sum fun z _ => mul_le_mul_of_nonneg_right
    (div_le_self (hw z) (hd z)) (cell_nonneg m _)

variable [Fintype X] [Fintype Y]
variable (w : X → ℝ) (v : Y → ℝ) (P : I → X × Y → ℂ)
  (m : I → ℕ) (f : I → X → ℂ) (g : I → Y → ℂ)

def orthogonalOn : Prop :=
  ∀ i j, m i = m j → i ≠ j →
    ∑ x, (w x : ℂ) * (f i x * conj (f j x)) = 0

omit [Fintype I] in
theorem fibre_orthogonal (hP : ∀ i z, ‖P i z‖ = 1)
    (he : ∀ i j, m i = m j → P i = P j)
    (ho : orthogonalOn w m f) {i j : I} (hij : i ≠ j) :
    ∑ z, product w v z * (sameCell m i j *
      (test P f g i z * conj (test P f g j z)).re) = 0 := by
  by_cases h : m i = m j
  · have hterm (z : X × Y) :
        (product w v z : ℂ) * (test P f g i z * conj (test P f g j z)) =
        ((w z.1 : ℂ) * (f i z.1 * conj (f j z.1))) *
        ((v z.2 : ℂ) * (g i z.2 * conj (g j z.2))) := by
      have hp : P j z * conj (P j z) = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hP j, one_pow, Complex.ofReal_one]
      simp only [test, product, Complex.ofReal_mul, map_mul, he i j h]
      calc
        _ = P j z * conj (P j z) *
              (((w z.1 : ℂ) * (f i z.1 * conj (f j z.1))) *
               ((v z.2 : ℂ) * (g i z.2 * conj (g j z.2)))) := by ring
        _ = _ := by rw [hp, one_mul]
    have hcomplex : ∑ z, (product w v z : ℂ) *
        (test P f g i z * conj (test P f g j z)) = 0 := by
      simp_rw [hterm]
      rw [Fintype.sum_prod_type]
      simp only [← mul_sum, ← sum_mul]
      rw [ho i j h hij, zero_mul]
    simpa only [sameCell, if_pos h, one_mul, Complex.re_sum, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.zero_re]
      using congrArg Complex.re hcomplex
  · simp [sameCell, h]

theorem fibre_raw (hP : ∀ i z, ‖P i z‖ = 1)
    (he : ∀ i j, m i = m j → P i = P j)
    (ho : orthogonalOn w m f) :
    ∑ i, ∑ j, ∑ z, product w v z *
      (sameCell m i j * (test P f g i z * conj (test P f g j z)).re) =
    ∑ i, energy w (f i) * energy v (g i) := by
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single_of_mem i (mem_univ i)]
  · unfold energy
    rw [← product_sum]
    refine sum_congr rfl fun z _ => ?_
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    simp only [sameCell, if_true, test, norm_mul, hP, one_mul, mul_pow, product]
  · exact fun j _ hij => fibre_orthogonal w v P m f g hP he ho hij.symm

end CircleLists
