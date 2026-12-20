import HolomorphicOverlaps.PlanePole

/-!
# Exact reciprocal target by free quadratic motions

Starting from a large positive real pole avoids any choice of a
complex logarithm for the residue.
-/

noncomputable section
namespace HolomorphicOverlaps
open AnalyticOverlaps.Field Set Metric Filter Topology

variable {J : Set ℂ} {R : ℝ} {x : ℂ}

lemma FreeMotion.large_pole (hc : IsCompact J) (hr : 0 < R) (hb : ∀ z ∈ J, ‖z‖ < R) :
    FreeMotion J (reciprocalAt R) := by
  have hn := Complex.ofReal_ne_zero.mpr hr.ne'
  let c : ℂ := -((R : ℂ)⁻¹)
  have hd (z : ℂ) (hz : z ∈ J) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      1 + (t : ℂ) * c * z ≠ 0 := by
    have hv : ‖(t : ℂ) * z‖ < ‖(R : ℂ)‖ := by
      rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_nonneg ht.1, abs_of_pos hr]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt (hb z hz)
    intro he
    have heq : (t : ℂ) * z = R := by
      unfold c at he
      field_simp at he
      linear_combination -he
    exact hv.ne (congrArg norm heq)
  let W := fun z => z / (1 + c * z)
  have hden (z : ℂ) (hz : z ∈ J) : 1 + c * z ≠ 0 := by
    simpa using hd z hz 1 ⟨zero_le_one, le_rfl⟩
  have hw : ContinuousOn W J :=
    continuousOn_id.div (by fun_prop) hden
  have hf : FreeMotion J W := FreeMotion.fraction hc c hd
  have hs := (FreeMotion.shift (hc.image_of_continuousOn hw) R).after hf hc hw
  have hshift : ContinuousOn ((fun z : ℂ => (R : ℂ) + z) ∘ W) J :=
    continuous_const.continuousOn.add hw
  have hscale : 0 < (R^2)⁻¹ := by positivity
  apply ((FreeMotion.dilate (hc.image_of_continuousOn hshift) hscale).after hs hc hshift).congr
  intro z hz
  have hm : (R : ℂ) - z ≠ 0 := by
    apply sub_ne_zero.mpr
    intro h
    have he := congrArg norm h
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr] at he
    exact (hb z hz).ne he.symm
  have he : 1 + c * z = ((R : ℂ) - z) / R := by
    unfold c
    field_simp
    ring
  simp only [Function.comp_apply, W, he, reciprocalAt, Complex.ofReal_inv, Complex.ofReal_pow]
  field_simp
  ring

theorem FreeMotion.reciprocal (hc : IsCompact J) (hs : IsPreconnected Jᶜ) (hx : x ∉ J) :
    FreeMotion J (reciprocalAt x) := by
  obtain ⟨R, hr, hb⟩ := hc.isBounded.exists_pos_norm_le
  have h : ∀ z ∈ J, ‖z‖ < R + 1 := fun z hz => (hb z hz).trans_lt (lt_add_one _)
  have hR : 0 < R + 1 := by positivity
  have hn : ((R + 1 : ℝ) : ℂ) ∉ J := by
    intro hm
    have he := h _ hm
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR] at he
    exact (lt_irrefl _ he)
  exact move_pole hc hs hn hx (FreeMotion.large_pole hc hR h)

end HolomorphicOverlaps
