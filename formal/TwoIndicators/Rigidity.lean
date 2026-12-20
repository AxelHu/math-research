import TwoIndicators.Comparison

/-!
All equality cases for the normalized problems. A supporting vector
is forced because the positive support function is differentiable.
This short proof uses the two-variable norm only through one-variable
variations and works at vanishing input coordinates as well.
-/

noncomputable section
namespace TwoIndicators

open Set Filter

variable {p q c d a b x y A B U V R S t : ℝ}

theorem exposing_coordinate (hpq : p.HolderConjugate q) (ha : 0 < a) (hb : 0 < b)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hf : x^q+y^q ≤ 1) (he : a*x+b*y = gauge p a b) :
    x = face p a b := by
  have hmin : IsLocalMin (fun u => gauge p u b - (u*x+b*y)) a := by
    filter_upwards [Ioi_mem_nhds ha] with u hu
    rw [he,sub_self]
    exact sub_nonneg.mpr (two_holder_unit hpq (le_of_lt hu) hb.le hx hy hf)
  have hg := gauge_deriv hpq.pos (hasDerivAt_id' a) (hasDerivAt_const a b) ha hb
  have hlin := ((hasDerivAt_id' a).mul_const x).add_const (b*y)
  have h := hmin.hasDerivAt_eq_zero (hg.sub hlin)
  simp only [one_mul,zero_mul,add_zero,sub_eq_zero] at h
  exact h.symm

theorem exposing_pair (hpq : p.HolderConjugate q) (ha : 0 < a) (hb : 0 < b)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hf : x^q+y^q ≤ 1) (he : a*x+b*y = gauge p a b) :
    x = face p a b ∧ y = face p b a := by
  refine ⟨exposing_coordinate hpq ha hb hx hy hf he,?_⟩
  exact exposing_coordinate hpq hb ha hy hx (by rwa [add_comm])
    (by rw [add_comm,he,gauge_comm])

/-- Both priority orders are extremal, each at the prescribed vector. -/
theorem equality_vectors (hpq : p.HolderConjugate q) (w : Arc p c d) (f : Feasible q A B U V)
    (h : Arc q R S)
    (he : c*A + d*B + (c*U*R + d*V*S) = profile p c d R S) :
    A+U = face p (c*R) (d*(1-S)) ∧ B = face p (d*(1-S)) (c*R) ∧
      A = face p (c*(1-R)) (d*S) ∧ B+V = face p (d*S) (c*(1-R)) := by
  have hx₁ := mul_pos w.1 h.1
  have hx₂ := mul_pos w.2.1 (sub_pos.mpr (h.swap.left_lt hpq.symm.lt))
  have hy₁ := mul_pos w.1 (sub_pos.mpr (h.left_lt hpq.symm.lt))
  have hy₂ := mul_pos w.2.1 h.2.1
  have hAU := add_nonneg f.left f.first.le
  have hBV := add_nonneg f.right f.second.le
  have h₁ := two_holder_unit hpq hx₁.le hx₂.le hAU f.right f.order₁
  have h₂ := two_holder_unit hpq hy₁.le hy₂.le f.left hBV f.order₂
  rw [linear_split,profile] at he
  obtain ⟨hX,hB⟩ := exposing_pair hpq hx₁ hx₂ hAU f.right f.order₁ (by linarith only [he,h₁,h₂])
  exact ⟨hX,hB,exposing_pair hpq hy₁ hy₂ f.left hBV f.order₂ (by linarith only [he,h₁,h₂])⟩

theorem optimal_model (hpq : p.HolderConjugate q) (w : Arc p c d)
    (ht : t ∈ Ioo (0:ℝ) 1) (he : ratioAt p q c d t = d/c)
    (f : Feasible q A B U V) (hm : mixture p c d A B U V = profileAt p q c d t) :
    let r := t^q⁻¹
    let s := (1-t)^q⁻¹
    A = face p (c*(1-r)) (d*s) ∧ B = face p (d*(1-s)) (c*r) ∧
      U = horizontal p c d r s ∧ V = vertical p c d r s := by
  have hu := mul_pos w.1 f.first
  have hv := mul_pos w.2.1 f.second
  have h := face_arc hpq hu hv
  obtain ⟨_,hR,hS⟩ := arc_parameter hpq.symm.lt h
  have hh := (face_pow hpq hu hv).trans (peak_forced hpq w ht he f hm).symm
  rw [hh] at hR hS
  have hl : c*A + d*B + (c*U*face p (c*U) (d*V) + d*V*face p (d*V) (c*U)) =
      profile p c d (face p (c*U) (d*V)) (face p (d*V) (c*U)) := by
    rw [face_support hpq hu hv,← hR,← hS]
    exact hm
  obtain ⟨hX,hB,hA,hY⟩ := equality_vectors hpq w f h hl
  dsimp only [horizontal,vertical]
  rw [hR,hS,← hX,← hB,← hY,← hA]
  simp

theorem equal_model (hpq : p.HolderConjugate q) (w : Arc p c d) (f : Feasible q A B U U)
    (hm : mixture p c d A B U U = gauge p 1 (c+d-1)) :
    A = B ∧ A / (A+U) = (c+d-1)^(p-1) := by
  have hc := sub_pos.mpr (w.left_lt hpq.lt)
  have hd := sub_pos.mpr (w.swap.left_lt hpq.lt)
  have hk := sub_pos.mpr (w.sum_gt hpq.lt)
  have h₁ := two_holder_unit hpq zero_le_one hk.le
    (add_nonneg f.left f.first.le) f.right f.order₁
  have h₂ := two_holder_unit hpq hk.le zero_le_one
    f.left (add_nonneg f.right f.first.le) f.order₂
  rw [equal_overlap w hpq.pos f.first.le] at hm
  have hbal := balance c d A B U
  rw [hm] at hbal
  rw [one_mul] at h₁
  rw [one_mul,gauge_comm] at h₂
  have e₁ : 1*(A+U)+(c+d-1)*B = gauge p 1 (c+d-1) := by
    rw [one_mul]
    apply mul_left_cancel₀ hd.ne'
    linarith only [hbal,mul_le_mul_of_nonneg_left h₁ hd.le,mul_le_mul_of_nonneg_left h₂ hc.le]
  have e₂ : (c+d-1)*A+1*(B+U) = gauge p (c+d-1) 1 := by
    rw [one_mul,gauge_comm]
    apply mul_left_cancel₀ hc.ne'
    linarith only [hbal,mul_le_mul_of_nonneg_left h₁ hd.le,mul_le_mul_of_nonneg_left h₂ hc.le]
  obtain ⟨hX,hB⟩ := exposing_pair hpq zero_lt_one hk
    (add_nonneg f.left f.first.le) f.right f.order₁ e₁
  have hA := exposing_coordinate hpq hk zero_lt_one f.left
    (add_nonneg f.right f.first.le) f.order₂ e₂
  exact ⟨hA.trans hB.symm,by rw [hX,hA,face_slope p zero_lt_one hk,div_one]⟩

end TwoIndicators
