import ConicDetection.Cells

/-!
# Necessary equations for the harmonic and Klein layouts

All three eliminations use individual cell equations. They do not
require passing to an algebraic closure or classifying conic symmetries.
-/

namespace ConicDetection.Four

variable {F : Type*} [Field F] {a b c d e s : F} {h : Fin 3 → F}

theorem impossible_N (hq : Good ⟨a,b,c,d,e⟩) (hx : h 0 ≠ 0)
    (hm : Fits .N ⟨a,b,c,d,e⟩ s h) : False := by
  have he : h 0*(0-1)*(0-d) = s*0 + h 0*(0-1)*(0-a) := cell hm 0 0 0 (by decide)
  apply hq.ad
  change a = d
  apply mul_left_cancel₀ hx
  linear_combination -he

theorem necessary_H (hq : Good ⟨a,b,c,d,e⟩) (hs : s ≠ 0) (hy : h 1 ≠ 0)
    (hm : Fits .H ⟨a,b,c,d,e⟩ s h) : Chart .H ⟨a,b,c,d,e⟩ := by
  let y := h 1
  let z := h 2
  have h22 : y*(1-b)*(1-d) = s*1 + y*(1-b)*(1-c) := cell hm 1 1 1 (by decide)
  have h33 : z*(1-c)*(1-e) = s*1 + z*(1-d)*(1-e) := cell hm 1 2 2 (by decide)
  have h0 : y*(0-b)*(0-d) = s*0 + z*(0-d)*(0-e) := cell hm 0 1 2 (by decide)
  have ha : y*(a-b)*(a-d) = s*a + z*(a-d)*(a-e) := cell hm 2 1 2 (by decide)
  have hb : y*b = z*e := by
    apply mul_left_cancel₀ (show d ≠ 0 from hq.d0)
    linear_combination h0
  have hp : (a-d)*(y-z) = s := by
    apply mul_left_cancel₀ (show a ≠ 0 from hq.a0)
    linear_combination ha + (a-d) * hb
  have hsum : y+z = 2*y*b := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr (show c ≠ d from hq.cd))
    linear_combination h22 - h33 - (c-d) * hb
  have hyz : y-z ≠ 0 := fun he => hs (by rw [← hp, he, mul_zero])
  change d = 2*a-c ∧ e*(2*b-1) = b
  constructor
  · apply mul_left_cancel₀ hyz
    linear_combination h22 + h33 - 2 * hp + (c-d) * hb
  · apply mul_left_cancel₀ (show y ≠ 0 from hy)
    linear_combination -e * hsum - hb

theorem necessary_K (hq : Good ⟨a,b,c,d,e⟩) (hy : h 1 ≠ 0) (hz : h 2 ≠ 0)
    (hm : Fits .K ⟨a,b,c,d,e⟩ s h) : Chart .K ⟨a,b,c,d,e⟩ := by
  let x := h 0
  let y := h 1
  let z := h 2
  have h12 : x*(0-1)*(0-b) = s*0 + y*(0-b)*(0-c) := cell hm 0 0 1 (by decide)
  have h31 : z*(0-a)*(0-e) = s*0 + x*(0-1)*(0-a) := cell hm 0 2 0 (by decide)
  have he : x*(e-1)*(e-b) = s*e + y*(e-b)*(e-c) := cell hm 6 0 1 (by decide)
  have hc : z*(c-a)*(c-e) = s*c + x*(c-1)*(c-a) := cell hm 4 2 0 (by decide)
  have h13 : x*(c-1)*(c-b) = s*c + z*(c-d)*(c-e) := cell hm 4 0 2 (by decide)
  have h23 : y*(1-c)*(1-d) = s*1 + z*(1-d)*(1-e) := cell hm 1 1 2 (by decide)
  have hxy : x = y*c := by
    apply mul_left_cancel₀ (show b ≠ 0 from hq.b0)
    linear_combination h12
  have hxz : x = z*e := by
    apply mul_left_cancel₀ (show a ≠ 0 from hq.a0)
    linear_combination -h31
  have hyz := hxy.symm.trans hxz
  have se : s = y*(e-b)*(c-1) := by
    apply mul_left_cancel₀ (show e ≠ 0 from hq.e0)
    linear_combination -he + (e-1)*(e-b) * hxy
  have sc : s = z*(c-a)*(1-e) := by
    apply mul_left_cancel₀ (show c ≠ 0 from hq.c0)
    linear_combination -hc - (c-1)*(c-a) * hxz
  have hd : d = c+e-c*e := by
    apply mul_left_cancel₀ (mul_ne_zero (show z ≠ 0 from hz)
      (sub_ne_zero.mpr (show c ≠ e from hq.ce)))
    linear_combination h13 - (c-1)*(c-b) * hxy + c * se - (c-1)*(c-e) * hyz
  have sd : s = (c-1)*(e-1)*(y-z) := by
    linear_combination -h23 - (1-d) * hyz - (y-z) * hd
  have ha : z*(a-c) = (c-1)*(y-z) := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr (show e ≠ 1 from hq.e1))
    linear_combination sd - sc
  have hb : y*(e-b) = (e-1)*(y-z) := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr (show c ≠ 1 from hq.c1))
    linear_combination sd - se
  change a*c = c+c*e-e ∧ b*e = e+c*e-c ∧ d = c+e-c*e
  refine ⟨?_, ?_, hd⟩
  · apply mul_left_cancel₀ (show z ≠ 0 from hz)
    linear_combination c * ha + (c-1) * hyz
  · apply mul_left_cancel₀ (show y ≠ 0 from hy)
    linear_combination -e * hb - (e-1) * hyz

end ConicDetection.Four
