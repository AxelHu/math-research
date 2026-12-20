import RareLevels.Powers
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! The common row is charged exactly once. The scalar estimate behind
that fact uses both concavity of x(1+x)^(u-1) and a midpoint bound. -/

noncomputable section
namespace RareLevels
open Set

variable {u a b : ℝ}

theorem negative_midpoint (hu : u ≤ 0) (ha : 0 < a) (hb : 0 < b) :
    2*((a+b)/2)^u ≤ a^u+b^u := by
  have hh : 0 < (a+b)/2 := by positivity
  have h₁ := Real.rpow_le_rpow_of_nonpos (mul_pos ha hb)
    (show a*b ≤ ((a+b)/2)^2 by nlinarith [sq_nonneg (a-b)]) hu
  rw [Real.mul_rpow ha.le hb.le,← Real.rpow_natCast_mul hh.le,
    mul_comm (↑(2:ℕ) : ℝ),Real.rpow_mul_natCast hh.le] at h₁
  nlinarith only [h₁,sq_nonneg (a^u-b^u),Real.rpow_nonneg ha.le u,Real.rpow_nonneg hb.le u]

theorem concave_mass (hu : 0 < u) (hu' : u < 1) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a*(1+a)^(u-1)+b*(1+b)^(u-1) ≤ (a+b)*(1+(a+b)/2)^(u-1) := by
  have h₁ : 0 < 1+a := by positivity
  have h₂ : 0 < 1+b := by positivity
  have h₃ : 0 < 1+(a+b)/2 := by positivity
  have hm := negative_midpoint (sub_nonpos.mpr hu'.le) h₁ h₂
  have hc := (Real.concaveOn_rpow hu.le hu'.le).2
    (show 1+a ∈ Ici (0:ℝ) from h₁.le) (show 1+b ∈ Ici (0:ℝ) from h₂.le)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  simp only [smul_eq_mul] at hc
  rw [show (1+a+(1+b))/2 = 1+(a+b)/2 by ring] at hm
  rw [show 1/2*(1+a)+1/2*(1+b) = 1+(a+b)/2 by ring] at hc
  rw [split_power h₁.le hu,split_power h₂.le hu,split_power h₃.le hu] at hc
  linarith only [hm,hc]

theorem midpoint_increment (hu : 0 < u) (hu' : u < 1) (ha : 0 ≤ a) :
    u*a*(1+a/2)^(u-1) ≤ (1+a)^u-1 := by
  let m := 1+a/2
  let f (x : ℝ) := (m+x)^u-(m-x)^u-2*u*m^(u-1)*x
  let g (x : ℝ) := u*((m+x)^(u-1)+(m-x)^(u-1)-2*m^(u-1))
  have h₀ : 0 ≤ a/2 := by positivity
  have hg (x : ℝ) (hx : x ∈ Icc (0:ℝ) (a/2)) : HasDerivAt f (g x) x := by
    have h₁ : 0 < m+x := by unfold m; linarith only [hx.1,ha]
    have h₂ : 0 < m-x := by unfold m; linarith only [hx.2]
    have h₃ := ((hasDerivAt_id' x).const_add m).rpow_const (p := u) (Or.inl h₁.ne')
    have h₄ := ((hasDerivAt_id' x).const_sub m).rpow_const (p := u) (Or.inl h₂.ne')
    have h₅ := (hasDerivAt_id' x).const_mul (2*u*m^(u-1))
    convert (h₃.sub h₄).sub h₅ using 1
    unfold g
    ring
  have hp (x : ℝ) (hx : x ∈ Icc (0:ℝ) (a/2)) : 0 ≤ g x := by
    have h₁ : 0 < m+x := by unfold m; linarith only [hx.1,ha]
    have h₂ : 0 < m-x := by unfold m; linarith only [hx.2]
    have hm := negative_midpoint (sub_nonpos.mpr hu'.le) h₁ h₂
    rw [show (m+x+(m-x))/2 = m by ring] at hm
    exact mul_nonneg hu.le (sub_nonneg.mpr hm)
  have hm : MonotoneOn f (Icc 0 (a/2)) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := g) (convex_Icc _ _)
    · exact fun x hx => (hg x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hg x (interior_subset hx)).hasDerivWithinAt
    · exact fun x hx => hp x (interior_subset hx)
  have h := hm (left_mem_Icc.mpr h₀) (right_mem_Icc.mpr h₀) h₀
  unfold f m at h
  rw [add_zero,sub_zero,show 1+a/2+a/2=1+a by ring,
    show 1+a/2-a/2=1 by ring,Real.one_rpow] at h
  linarith only [h]

theorem common_row (hu : 0 < u) (hu' : u < 1) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    u*(a*(1+a)^(u-1)+b*(1+b)^(u-1)) ≤ (1+(a+b))^u-1 := by
  apply le_trans (mul_le_mul_of_nonneg_left (concave_mass hu hu' ha hb) hu.le)
  rw [← mul_assoc]
  exact midpoint_increment hu hu' (add_nonneg ha hb)

end RareLevels
