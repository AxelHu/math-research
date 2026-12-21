import CircleLists.Ordered.Quadratic

/-! Weighted Schur comparison. Positive row weights allow arbitrary pin masses in the normalized finite model. -/

noncomputable section
open Finset Matrix
open scoped Classical ComplexConjugate ComplexOrder MatrixOrder

namespace CircleLists.Ordered

namespace Schur

theorem split_cost {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (u v : ℝ) :
    u*v*2 ≤ b*(u^2/a)+a*(v^2/b) := by
  field_simp
  nlinarith only [sq_nonneg (b*u-a*v)]

variable {Z : Type*} (A : Matrix Z Z ℂ) (w : Z → ℝ) (x : Z → ℂ)

def bill (z y : Z) := ‖A z y‖ * w y * (‖x z‖^2/w z)

theorem pair (h : A.IsHermitian) (hw : ∀ z, 0 < w z) (z y : Z) :
    (conj (x z)*(A z y * x y)).re*2 ≤ bill A w x z y + bill A w x y z := by
  have hh : ‖A y z‖ = ‖A z y‖ := by
    rw [←h.apply z y,norm_star]
  unfold bill
  rw [hh]
  have he := Complex.re_le_norm (conj (x z)*(A z y * x y))
  rw [norm_mul,norm_mul,RCLike.norm_conj] at he
  have hs := split_cost (hw z) (hw y) ‖x z‖ ‖x y‖
  linarith only [he,mul_le_mul_of_nonneg_left hs (norm_nonneg (A z y))]

variable [Fintype Z] {A w} {M : ℝ}

theorem rows (hw : ∀ z, 0 < w z) (hr : ∀ z, ∑ y, ‖A z y‖ * w y ≤ M * w z)
    (z : Z) : (∑ y, bill A w x z y) ≤ M * ‖x z‖^2 := by
  unfold bill
  rw [←Finset.sum_mul]
  apply (mul_le_mul_of_nonneg_right (hr z) (div_nonneg (sq_nonneg _) (hw z).le)).trans
  rw [mul_assoc,mul_div_cancel₀ _ (hw z).ne']

theorem majorant [DecidableEq Z] (h : A.IsHermitian) (hw : ∀ z, 0 < w z)
    (hr : ∀ z, ∑ y, ‖A z y‖ * w y ≤ M * w z) : A ≤ M • (1 : Matrix Z Z ℂ) := by
  apply scalar_bound h
  intro u
  have hb := sum_le_sum (s:=univ) (fun z _ =>
    sum_le_sum (s:=univ) (fun y _ => pair A w u h hw z y))
  simp only [sum_add_distrib,←Finset.sum_mul] at hb
  rw [show (∑ z, ∑ y, bill A w u y z) = ∑ z, ∑ y, bill A w u z y from sum_comm] at hb
  have hc := sum_le_sum (s:=univ) (fun z _ => rows u hw hr z)
  rw [←Finset.mul_sum] at hc
  rw [quad_sum,quad_self]
  linarith only [hb,hc]

end Schur

end CircleLists.Ordered
