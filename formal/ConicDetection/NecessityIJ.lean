import ConicDetection.Necessity

/-!
# The two interpolation layouts and the complete necessity statement
-/

namespace ConicDetection.Four

open PhaseDetection.Refinement

variable {F : Type*} [Field F] {a b c d e s : F} {h : Fin 3 → F}

theorem necessary_I (hq : Good ⟨a,b,c,d,e⟩) (hs : s ≠ 0) (hx : h 0 ≠ 0)
    (hm : Fits .I ⟨a,b,c,d,e⟩ s h) : Chart .I ⟨a,b,c,d,e⟩ := by
  let x := h 0
  let y := h 1
  let z := h 2
  have h11 : x*(0-d)*(0-e) = s*0 + x*(0-1)*(0-a) := cell hm 0 0 0 (by decide)
  have hb : x*(b-d)*(b-e) = s*b + z*(b-d)*(b-e) := cell hm 3 0 2 (by decide)
  have hc : x*(c-d)*(c-e) = s*c + z*(c-d)*(c-e) := cell hm 4 0 2 (by decide)
  have h22 : y*(e-1)*(e-b) = s*e + y*(e-b)*(e-c) := cell hm 6 1 1 (by decide)
  have hu : y*(c-1)*(c-b) = s*c + x*(c-1)*(c-a) := cell hm 4 1 0 (by decide)
  have hv : y*(d-1)*(d-b) = s*d + x*(d-1)*(d-a) := cell hm 5 1 0 (by decide)
  have hp : a = d*e := equal_product hx h11
  have hxz : x-z ≠ 0 := by
    intro he
    apply mul_ne_zero hs (show b ≠ 0 from hq.b0)
    linear_combination -hb + (b-d)*(b-e) * he
  have hbc : b*c = d*e := by
    apply mul_left_cancel₀ (mul_ne_zero hxz (sub_ne_zero.mpr (show b ≠ c from hq.bc)))
    linear_combination c * hb - b * hc
  have hij := interpolate (show c ≠ d from hq.cd) hu hv
  have elim : e*(a-b)*(d-1) = (c*d-a)*(e-b) := by
    apply mul_left_cancel₀ hs
    linear_combination (e-b) * hij - (a-b)*(d-1) * h22
  change a = b*c ∧ a = d*e ∧ d*(c+(c-2)*e) = c^2-e
  refine ⟨hp.trans hbc.symm, hp, ?_⟩
  apply mul_left_cancel₀ (mul_ne_zero (show d ≠ 0 from hq.d0) (show e ≠ 0 from hq.e0))
  rw [hp] at elim
  linear_combination c * elim - (c*d-2*d*e+e) * hbc

theorem necessary_J (hq : Good ⟨a,b,c,d,e⟩) (hs : s ≠ 0) (hx : h 0 ≠ 0)
    (hm : Fits .J ⟨a,b,c,d,e⟩ s h) : Chart .J ⟨a,b,c,d,e⟩ := by
  let x := h 0
  let y := h 1
  let z := h 2
  have h11 : x*(0-b)*(0-d) = s*0 + x*(0-1)*(0-a) := cell hm 0 0 0 (by decide)
  have h22 : y*(a-1)*(a-c) = s*a + y*(a-b)*(a-c) := cell hm 2 1 1 (by decide)
  have h33 : z*(1-a)*(1-e) = s*1 + z*(1-d)*(1-e) := cell hm 1 2 2 (by decide)
  have hd : y*(d-1)*(d-c) = s*d + x*(d-1)*(d-a) := cell hm 5 1 0 (by decide)
  have he : y*(e-1)*(e-c) = s*e + x*(e-1)*(e-a) := cell hm 6 1 0 (by decide)
  have hb : z*(b-a)*(b-e) = s*b + x*(b-1)*(b-a) := cell hm 3 2 0 (by decide)
  have hc : z*(c-a)*(c-e) = s*c + x*(c-1)*(c-a) := cell hm 4 2 0 (by decide)
  have hp : a = b*d := equal_product hx h11
  have hij := interpolate (show d ≠ e from hq.de) hd he
  rw [mul_right_comm x] at hb hc
  have hik := interpolate (show b ≠ c from hq.bc) hb hc
  have elim₁ : a*(d-1)*(e-1) = (d*e-a)*(b-1) := by
    apply mul_left_cancel₀ hs
    linear_combination (b-1) * hij - (d-1)*(e-1) * h22
  have elim₂ : (b-a)*(c-a) = (b*c-a)*(d-a) := by
    apply mul_left_cancel₀ hs
    linear_combination (d-a) * hik - (b-a)*(c-a) * h33
  rw [hp] at elim₁ elim₂
  change a = b*d ∧ c*(b*d-2*d+1) = d*(b-d) ∧ e*(b*d-2*b+1) = b*(d-b)
  refine ⟨hp, ?_, ?_⟩
  · apply mul_left_cancel₀ (show b ≠ 0 from hq.b0)
    linear_combination elim₂
  · apply mul_left_cancel₀ (show d ≠ 0 from hq.d0)
    linear_combination elim₁

/-- No extra projective configurations occur within any of the five layouts. -/
theorem necessary {q : Sites F} {l : Layout} {X Y : Fin 4 → Quad F} (hs : Good q)
    (hm : Meets l q X Y) (hd : defect (phase F) X Y ≠ 0) : Chart l q := by
  obtain ⟨s,h,hs',hh,hf⟩ := normal_form hs hm hd
  cases q
  cases l
  · exact necessary_H hs hs' (hh 1) hf
  · exact (impossible_N hs (hh 0) hf).elim
  · exact necessary_I hs hs' (hh 0) hf
  · exact necessary_J hs hs' (hh 0) hf
  · exact necessary_K hs (hh 1) (hh 2) hf

end ConicDetection.Four
