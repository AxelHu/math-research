import TwoIndicators.Signs
import TwoIndicators.Equal
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Order.Compact

/-! The profile has an interior maximum, a unique critical point and
strictly increasing and decreasing branches. The optimum is attained
by positive scaled masses from the two equality directions. -/

noncomputable section
namespace TwoIndicators

open Set

variable {p q c d R S t : ℝ}

theorem gauge_continuous {f g : ℝ → ℝ} (hp : 0 < p)
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun t => gauge p (f t) (g t)) :=
  (Real.continuous_rpow_const (inv_pos.mpr hp).le).comp
    (((Real.continuous_rpow_const hp.le).comp hf).add
      ((Real.continuous_rpow_const hp.le).comp hg))

theorem profile_continuous (hpq : p.HolderConjugate q) :
    Continuous (profileAt p q c d) := by
  have hR := Real.continuous_rpow_const hpq.symm.inv_nonneg
  have hS := hR.comp (continuous_const.sub continuous_id : Continuous (fun t : ℝ => 1-t))
  exact (gauge_continuous hpq.pos (continuous_const.mul hR)
    (continuous_const.mul (continuous_const.sub hS))).add
    (gauge_continuous hpq.pos (continuous_const.mul (continuous_const.sub hR))
      (continuous_const.mul hS))

theorem profile_boundary (hpq : p.HolderConjugate q) (w : Arc p c d) :
    profileAt p q c d 0 = 1 ∧ profileAt p q c d 1 = 1 := by
  have hz : gauge p 0 0 = 0 := by
    simp [gauge,Real.zero_rpow hpq.ne_zero, Real.zero_rpow (inv_ne_zero hpq.ne_zero)]
  simp [profileAt,profile,Real.zero_rpow (inv_ne_zero hpq.symm.ne_zero),hz,w.gauge_eq]

theorem arc_parameter (hq : 1 < q) (h : Arc q R S) :
    R^q ∈ Ioo (0:ℝ) 1 ∧ (R^q)^q⁻¹ = R ∧ (1-R^q)^q⁻¹ = S := by
  have hq₀ : 0 < q := by linarith
  have he : 1-R^q = S^q := by linarith [h.2.2]
  refine ⟨⟨Real.rpow_pos_of_pos h.1 _,?_⟩,Real.rpow_rpow_inv h.1.le hq₀.ne',?_⟩
  · exact sub_pos.mp (he.symm ▸ Real.rpow_pos_of_pos h.2.1 q)
  · rw [he,Real.rpow_rpow_inv h.2.1.le hq₀.ne']

theorem profile_above_one (hpq : p.HolderConjugate q) (w : Arc p c d) :
    ∃ t ∈ Ioo (0:ℝ) 1, 1 < profileAt p q c d t := by
  obtain ⟨A,U,f,_,he⟩ := equal_cost_attains hpq w
  obtain ⟨R,S,h,_,hF⟩ := mixture_le_profile hpq w f
  obtain ⟨ht,hR,hS⟩ := arc_parameter hpq.symm.lt h
  refine ⟨R^q, ht, ?_⟩
  rw [profileAt,hR,hS]
  rw [he] at hF
  have hk := sub_pos.mpr (w.sum_gt hpq.lt)
  apply lt_of_lt_of_le _ hF
  rw [gauge,Real.one_rpow]
  exact Real.one_lt_rpow (lt_add_of_pos_right _ (Real.rpow_pos_of_pos hk _))
    (inv_pos.mpr hpq.pos)

theorem profile_peak (hpq : p.HolderConjugate q) (w : Arc p c d) :
    ∃ t ∈ Ioo (0:ℝ) 1, IsMaxOn (profileAt p q c d) (Icc 0 1) t ∧
      ratioAt p q c d t = d/c := by
  obtain ⟨s,hs,hgt⟩ := profile_above_one hpq w
  obtain ⟨t,ht,hmax⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc (0:ℝ) 1).Nonempty from ⟨s,hs.1.le,hs.2.le⟩)
    (profile_continuous (c := c) (d := d) hpq).continuousOn
  have ht₁ := hgt.trans_le (hmax (show s ∈ Icc (0:ℝ) 1 from ⟨hs.1.le,hs.2.le⟩))
  obtain ⟨h₀,h₁⟩ := profile_boundary hpq w
  have ht' : t ∈ Ioo (0:ℝ) 1 := by
    refine ⟨lt_of_le_of_ne ht.1 ?_,lt_of_le_of_ne ht.2 ?_⟩
    · rintro rfl
      exact ht₁.ne h₀.symm
    · rintro rfl
      exact ht₁.ne h₁.symm
  obtain ⟨k,hk,hder⟩ := slope_sign hpq w ht'
  have hlocal := hmax.isLocalMax (Icc_mem_nhds ht'.1 ht'.2)
  have he := hlocal.hasDerivAt_eq_zero hder
  exact ⟨t,ht',hmax,sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hk.ne')⟩

theorem profile_unimodal (hpq : p.HolderConjugate q) (w : Arc p c d)
    (ht : t ∈ Ioo (0:ℝ) 1) (he : ratioAt p q c d t = d/c) :
    StrictMonoOn (profileAt p q c d) (Icc 0 t) ∧
      StrictAntiOn (profileAt p q c d) (Icc t 1) := by
  have hc := profile_continuous (c := c) (d := d) hpq
  constructor
  · refine strictMonoOn_of_deriv_pos (convex_Icc 0 t) hc.continuousOn ?_
    intro x hx
    rw [interior_Icc] at hx
    have hx' : x ∈ Ioo (0:ℝ) 1 := ⟨hx.1,hx.2.trans ht.2⟩
    obtain ⟨k,hk,hder⟩ := slope_sign hpq w hx'
    rw [hder.deriv]
    exact mul_pos hk (sub_pos.mpr (he ▸ ratioAt_strict hpq w hx' ht hx.2))
  · refine strictAntiOn_of_deriv_neg (convex_Icc t 1) hc.continuousOn ?_
    intro x hx
    rw [interior_Icc] at hx
    have hx' : x ∈ Ioo (0:ℝ) 1 := ⟨ht.1.trans hx.1,hx.2⟩
    obtain ⟨k,hk,hder⟩ := slope_sign hpq w hx'
    rw [hder.deriv]
    exact mul_neg_of_pos_of_neg hk (sub_neg.mpr (he ▸ ratioAt_strict hpq w ht hx' hx.1))

end TwoIndicators
