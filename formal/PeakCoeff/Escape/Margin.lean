import PeakCoeff.Escape.Return

/-! The return reward must decrease strongly enough that mixing two
consecutive odd lengths is beneficial. A uniform quantitative bound
uses a smaller arc in base three. -/

noncomputable section
namespace PeakEscape
open PeakDigits PeakWindow Real Set

def radius (s : ℕ) : ℝ := if s=3 then π/6 else π/4
def center (s : ℕ) := threshold s+middle s
def smallArc (s : ℕ) := Ioo (-radius s) (radius s)

variable {s : ℕ} (hs : 3≤s)
include hs

theorem center_mem : center s∈smallArc s := by
  have h := angle_range hs
  unfold center smallArc radius
  split_ifs with h3
  · subst s
    norm_num [middle,contact,edge]
    constructor <;> linarith [pi_pos]
  · constructor <;> linarith [middle_neg hs,middle_range hs]

theorem point_margin {t : ℝ} (ht : t∈smallArc s) :
    rate s*((s:ℝ)+1)<(s:ℝ)*sin (edge s)*cos t := by
  have hd : |t|<radius s := abs_lt.mpr ht
  have hp : radius s≤π := by unfold radius; split_ifs <;> linarith [pi_pos]
  have hv := Real.strictAntiOn_cos (show |t|∈Icc 0 π from ⟨abs_nonneg _,hd.le.trans hp⟩)
    (show radius s∈Icc 0 π from ⟨(abs_nonneg _).trans hd.le,hp⟩) hd
  rw [cos_abs] at hv
  by_cases h3 : s=3
  · subst s
    rw [radius,if_pos rfl,cos_pi_div_six] at hv
    norm_num [rate,edge,sin_pi_div_three]
    nlinarith only [mul_lt_mul_of_pos_left hv (by positivity : 0<√3),Real.sq_sqrt
      (by norm_num : (0:ℝ)≤3)]
  · have hb : (4:ℝ)≤s := by exact_mod_cast (show 4≤s by omega)
    rw [radius,if_neg h3,cos_pi_div_four] at hv
    have hc : (7:ℝ)/10<cos t := by
      have hr : (7:ℝ)/5<√2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
      linarith
    have he : (12:ℝ)/5<(s:ℝ)*sin (edge s) := by
      linarith only [mul_le_mul_of_nonneg_left (sine_chord (edge_pos hs).le
        (edge_third hs)) (positive hs).le,edge_eq hs,pi_gt_three]
    have hh : rate s*((s:ℝ)+1) ≤ 5/3 := by
      rw [rate,div_mul_eq_mul_div,div_le_iff₀ (by linarith only [hb])]
      linarith only [hb]
    linarith only [hh,mul_lt_mul_of_pos_left hc
      (by linarith only [he] : (0:ℝ)<s*sin (edge s)),he]

theorem secant_margin {x y : ℝ} (hx : x∈smallArc s) (hy : y∈smallArc s) (hlt : x<y) :
    rate s*((s:ℝ)+1)*(y-x)<(s:ℝ)*sin (edge s)*(sin y-sin x) := by
  let f (t : ℝ) := (s:ℝ)*sin (edge s)*sin t - rate s*((s:ℝ)+1)*t
  have hm : StrictMonoOn f (smallArc s) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo _ _) (by unfold f; fun_prop)
    intro t ht
    have he : deriv f t = (s:ℝ)*sin (edge s)*cos t-rate s*((s:ℝ)+1)*1 :=
      (((hasDerivAt_sin t).const_mul _).sub ((hasDerivAt_id' t).const_mul _)).deriv
    rw [he,mul_one]
    exact sub_pos.mpr (point_margin hs (interior_subset ht))
  have he := hm hx hy hlt
  unfold f at he
  linarith only [he]

end PeakEscape
