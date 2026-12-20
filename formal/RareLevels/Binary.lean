import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
A direct two-indicator bound at order two. The variables A,B are the
singleton coefficients and U,V the two coefficients of the common
atom. Either assignment of the common atom is allowed in the hypotheses.
-/

noncomputable section
namespace RareLevels

variable {A B U V c d D : ℝ}

theorem joint_bound {s t x : ℝ} (hc : 0 < c) (hd : 0 ≤ d)
    (hx : 0 ≤ x) (hu : 0 ≤ U) (hv : 0 ≤ V) (ht : 0 ≤ t)
    (hs' : s^2 = 2*x*U) (hv' : V ≤ s+t) :
    Real.sqrt ((c*U)^2+(d*V)^2) ≤ c*U+d^2*x/c+d*t := by
  let z := c*U+d^2*x/c
  have hz : 0 ≤ z := by unfold z; positivity
  have hz' : (c*U)^2 + (d*s)^2 ≤ z^2 := by
    have he : z^2 = (c*U)^2 + (d*s)^2 + (d^2*x/c)^2 := by
      unfold z
      rw [mul_pow d s,hs']
      field_simp
      ring
    rw [he]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hs'' : d*s ≤ z := by nlinarith only [hz',hz,sq_nonneg (c*U)]
  have hd' := mul_le_mul_of_nonneg_left hv' hd
  apply (Real.sqrt_le_iff).mpr
  refine ⟨add_nonneg hz (mul_nonneg hd ht),?_⟩
  change _ ≤ (z+d*t)^2
  have hh := pow_le_pow_left₀ (mul_nonneg hd hv) hd' 2
  nlinarith only [hh,hz',mul_le_mul_of_nonneg_right hs'' (mul_nonneg hd ht)]

theorem binary_bound (hc : 0 < c) (hd : 0 ≤ d) (hw : c^2+d^2=1)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hu : 0 ≤ U) (hv : 0 ≤ V)
    (h₁ : (A+U)^2+B^2 ≤ D) (h₂ : A^2+(B+V)^2 ≤ D) :
    (c*A+d*B+Real.sqrt ((c*U)^2+(d*V)^2))^2 ≤ (1/c^2+d^2)*D := by
  let x := A+U
  let y := Real.sqrt (D-x^2)
  let s := Real.sqrt (2*x*U)
  have hx : 0 ≤ x := add_nonneg ha hu
  have hy : 0 ≤ y := Real.sqrt_nonneg _
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hy' : y^2 = D-x^2 := Real.sq_sqrt (by unfold x; nlinarith)
  have hs' : s^2 = 2*x*U := Real.sq_sqrt (by positivity)
  have hby : B ≤ y := by unfold x at hy'; nlinarith
  have hvs : V ≤ s+(y-B) := by
    have h : (B+V)^2 ≤ (s+y)^2 := by
      unfold x at hs' hy'
      nlinarith only [h₂,hs',hy',sq_nonneg U,mul_nonneg hs hy]
    nlinarith only [h,hs,hy,hb,hv]
  have hm := joint_bound hc hd hx hu hv (sub_nonneg.mpr hby) hs' hvs
  have hl : c*A+d*B+Real.sqrt ((c*U)^2+(d*V)^2) ≤ x/c+d*y := by
    have he : c*A+d*B+(c*U+d^2*x/c+d*(y-B)) = x/c+d*y := by
      unfold x
      field_simp
      linarith only [congrArg (fun z : ℝ => z*(A+U)) hw]
    rw [← he]
    exact add_le_add_right hm _
  have hh := pow_le_pow_left₀ (by positivity) hl 2
  apply hh.trans
  have he : (1/c^2+d^2)*D = (x/c+d*y)^2+(d*x-y/c)^2 := by
    rw [show D = x^2+y^2 by linarith only [hy']]
    field_simp
    ring
  rw [he]
  exact le_add_of_nonneg_right (sq_nonneg _)

end RareLevels
