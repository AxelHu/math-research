import CircleLists.Ordered.Comparison

/-! Finite probability averages and a Gram variance identity. The weights may vanish. -/

noncomputable section
open Finset Matrix
open scoped Classical ComplexConjugate ComplexOrder MatrixOrder

namespace CircleLists.Ordered

variable {Z W I : Type*}

theorem psd_scale {H : Matrix Z Z ℂ} (h : H.PosSemidef) {a : ℝ} (ha : 0 ≤ a) :
    (a • H).PosSemidef := by
  have he : a • H = (a:ℂ) • H := by
    ext i j
    rw [Matrix.smul_apply,Matrix.smul_apply,Complex.real_smul,smul_eq_mul]
  rw [he]
  exact h.smul (Complex.zero_le_real.mpr ha)

theorem order_scale {A B : Matrix Z Z ℂ} (h : A ≤ B) {a : ℝ} (ha : 0 ≤ a) :
    a • A ≤ a • B := by
  rw [Matrix.le_iff]
  erw [←smul_sub a B A]
  exact psd_scale (Matrix.le_iff.mp h) ha

theorem scale_order {H : Matrix Z Z ℂ} (h : H.PosSemidef) {a b : ℝ} (hab : a ≤ b) :
    a • H ≤ b • H := by
  rw [Matrix.le_iff]
  erw [←sub_smul b a H]
  exact psd_scale h (sub_nonneg.mpr hab)

variable [Fintype I]

structure Weights (I : Type*) [Fintype I] where
  p : I → ℝ
  nn : ∀ i, 0 ≤ p i
  total : ∑ i, p i = 1

namespace Weights

variable (P : Weights I)

def avg (T : I → Matrix Z W ℂ) := ∑ i, P.p i • T i

theorem mono {A B : I → Matrix Z Z ℂ} (h : ∀ i, A i ≤ B i) : P.avg A ≤ P.avg B :=
  sum_le_sum (fun i _ => order_scale (h i) (P.nn i))

variable [Fintype W]

theorem variance (T : I → Matrix Z W ℂ) :
    P.avg (fun i => gram (T i)) - gram (P.avg T) =
      P.avg (fun i => gram (T i - P.avg T)) := by
  let M := P.avg T
  have subGram (i : I) : gram (T i - M) =
      gram (T i) - T i * Mᴴ - M * (T i)ᴴ + gram M := by
    rw [gram,conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub]
    unfold gram
    abel
  have hL : (∑ i, P.p i • (T i * Mᴴ)) = gram M := by
    erw [←show (∑ i, P.p i • T i) * Mᴴ = _ from
      (Matrix.sum_mul _ _ _).trans (sum_congr rfl (fun i _ => Matrix.smul_mul (P.p i) (T i) Mᴴ))]
    rfl
  have hR : (∑ i, P.p i • (M * (T i)ᴴ)) = gram M := by
    have he : (∑ i, P.p i • (T i)ᴴ) = Mᴴ := by
      simp only [M,avg,conjTranspose_sum,conjTranspose_smul,star_trivial]
    erw [←show M * ∑ i, P.p i • (T i)ᴴ = _ from
      (Matrix.mul_sum _ _ _).trans (sum_congr rfl (fun i _ => Matrix.mul_smul M (P.p i) (T i)ᴴ)),he]
    rfl
  change (∑ i, P.p i • gram (T i)) - gram M =
    ∑ i, P.p i • gram (T i - M)
  have he (i : I) : P.p i • gram (T i-M) =
      P.p i • gram (T i) - P.p i • (T i * Mᴴ) - P.p i • (M * (T i)ᴴ) + P.p i • gram M := by
    erw [subGram,smul_add (P.p i) _ _,smul_sub (P.p i) _ _,smul_sub (P.p i) _ _]
    rfl
  have h₀ : (∑ i, P.p i • gram M) = gram M :=
    (sum_smul (s:=univ) (f:=P.p) (x:=gram M)).symm.trans
      (by rw [P.total,one_smul])
  simp only [he,sum_add_distrib,sum_sub_distrib,hL,hR,h₀]
  abel

theorem jensen [Fintype Z] (T : I → Matrix Z W ℂ) :
    gram (P.avg T) ≤ P.avg (fun i => gram (T i)) := by
  rw [Matrix.le_iff,variance]
  exact posSemidef_sum _ (fun i _ => psd_scale (gram_psd _) (P.nn i))

end Weights

end CircleLists.Ordered
