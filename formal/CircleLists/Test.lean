import CircleLists.Overlap
import CircleLists.Lower

/-! The only operator input is a bound on the bilinear line kernel at
each pair of distinct frequencies. -/
noncomputable section
open Finset
open scoped ComplexConjugate
namespace CircleLists

variable {I X Y : Type*}

def product (w : X → ℝ) (v : Y → ℝ) (z : X × Y) := w z.1 * v z.2

def test (P : I → X × Y → ℂ) (f : I → X → ℂ) (g : I → Y → ℂ)
    (i : I) (z : X × Y) := P i z * f i z.1 * g i z.2

def difference (P : I → X × Y → ℂ) (K : X × Y → I → I → ℝ)
    (i j : I) (z : X × Y) : ℂ :=
  (K z i j : ℂ) * (P i z * conj (P j z))

variable [Fintype X] [Fintype Y]
def LineBound (w : X → ℝ) (v : Y → ℝ) (H : X × Y → ℂ) (u : ℝ) : Prop :=
  ∀ (a : X → ℂ) (b : Y → ℂ),
    ∑ z, product w v z * (H z * a z.1 * b z.2).re ≤
      u * (Real.sqrt (energy w a) * Real.sqrt (energy v b))

theorem product_sum (w a : X → ℝ) (v b : Y → ℝ) :
    ∑ z, product w v z * product a b z = (∑ x, w x * a x) * (∑ y, v y * b y) := by
  rw [Fintype.sum_prod_type, sum_mul]
  simp only [product, mul_sum]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring

variable [Fintype I]
variable (w : X → ℝ) (v : Y → ℝ)
  (P : I → X × Y → ℂ) (K : X × Y → I → I → ℝ)
  (f : I → X → ℂ) (g : I → Y → ℂ)

def entry (i j : I) : ℝ :=
  ∑ z, product w v z / product (density f) (density g) z *
    (K z i j * (test P f g i z * conj (test P f g j z)).re)

theorem offdiag (i j : I) {u : ℝ} (h : LineBound w v (difference P K i j) u) :
    entry w v P K f g i j ≤
      u * (Real.sqrt (energy w (pair f i j)) * Real.sqrt (energy v (pair g i j))) := by
  refine le_trans ?_ (h (pair f i j) (pair g i j))
  unfold entry
  refine le_of_eq (sum_congr rfl fun z _ => ?_)
  have he :
      difference P K i j z * pair f i j z.1 * pair g i j z.2 =
      (K z i j : ℂ) * (test P f g i z * conj (test P f g j z)) /
      (product (density f) (density g) z : ℂ) := by
    simp only [test, difference, pair, product, map_mul, Complex.ofReal_mul, div_eq_mul_inv,
      mul_inv_rev]
    ring
  rw [he, Complex.div_ofReal_re]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

theorem diag (hw : ∀ x, 0 ≤ w x) (hv : ∀ y, 0 ≤ v y)
    (i : I) (hP : ∀ z, ‖P i z‖ = 1) (hK : ∀ z, K z i i = 1)
    (hf : energy w (f i) ≤ 1) (hg : energy v (g i) ≤ 1) :
    entry w v P K f g i i ≤ 1 := by
  have hu : entry w v P K f g i i ≤ energy w (f i) * energy v (g i) := by
    unfold energy entry
    rw [← product_sum]
    refine sum_le_sum fun z _ => ?_
    have hd : 1 ≤ product (density f) (density g) z :=
      one_le_mul_of_one_le_of_one_le (one_le_density _ _) (one_le_density _ _)
    have hwv := mul_nonneg (hw z.1) (hv z.2)
    rw [hK z, one_mul, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    simp only [test, norm_mul, hP, one_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (div_le_self hwv hd)
      (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  exact hu.trans ((mul_le_mul hf hg (energy_nonneg hv _) zero_le_one).trans (by simp))

end CircleLists
