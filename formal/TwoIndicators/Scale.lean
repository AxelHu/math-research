import TwoIndicators.Chord
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! The positive quadrant of the unit circle and its scaled chords.
The parameter g in the auxiliary curve is the q-th power of z. -/

noncomputable section
namespace TwoIndicators

open Set

variable {q g h a b z u v : ℝ}

def base (q g v : ℝ) : ℝ := 1 + g * v^q

def radius (q g v : ℝ) : ℝ := base q g v ^ (-q⁻¹)

def density (q g v : ℝ) : ℝ := base q g v ^ (-q⁻¹ - 1)

theorem base_pos (q : ℝ) (hg : 0 < g) (hv : 0 < v) : 0 < base q g v := by
  unfold base
  positivity

theorem radius_pos (q : ℝ) (hg : 0 < g) (hv : 0 < v) : 0 < radius q g v :=
  Real.rpow_pos_of_pos (base_pos q hg hv) _

theorem density_pos (q : ℝ) (hg : 0 < g) (hv : 0 < v) : 0 < density q g v :=
  Real.rpow_pos_of_pos (base_pos q hg hv) _

theorem radius_deriv (hq : 1 < q) (hg : 0 < g) (hv : 0 < v) :
    HasDerivAt (radius q g) (-g * v^(q-1) * density q g v) v := by
  have h₀ := Real.hasDerivAt_rpow_const (x := v) (p := q) (Or.inl hv.ne')
  have h₁ : HasDerivAt (base q g) (g * (q*v^(q-1))) v := (h₀.const_mul g).const_add 1
  have h₂ := h₁.rpow_const (p := -q⁻¹) (Or.inl (base_pos q hg hv).ne')
  have hq₀ : 0 < q := by linarith
  convert h₂ using 1
  unfold density
  field_simp

def circle (hq : 1 < q) (hg : 0 < g) : Curve q where
  X x := -(radius q g x) / g
  Y x := x * radius q g x
  w := density q g
  pos _ := density_pos q hg
  dx x hx := by
    convert (radius_deriv hq hg hx).neg.div_const g using 1
    field_simp
  dy x hx := by
    have hv := (hasDerivAt_id' x).mul (radius_deriv hq hg hx)
    have he : radius q g x = base q g x * density q g x := by
      rw [radius, density, Real.rpow_sub_one (base_pos q hg hx).ne', mul_div_cancel₀ _ (base_pos q hg hx).ne']
    convert hv using 1
    rw [he, base, Real.rpow_sub_one hx.ne']
    field_simp
    ring

theorem density_ratio (hq : 1 < q) (hg : 0 < g) (hgh : g < h) :
    StrictAntiOn (fun v => density q h v / density q g v) (Ioi 0) := by
  have hh := hg.trans hgh
  have hq₀ : 0 < q := by linarith
  intro u hu v hv huv
  have hu₀ : 0 < u := hu
  have hv₀ : 0 < v := hv
  change density q h v / density q g v < density q h u / density q g u
  unfold density
  rw [← Real.div_rpow (base_pos q hh hv₀).le (base_pos q hg hv₀).le,
    ← Real.div_rpow (base_pos q hh hu₀).le (base_pos q hg hu₀).le]
  apply Real.rpow_lt_rpow_of_neg (div_pos (base_pos q hh hu₀) (base_pos q hg hu₀))
    _ (by linarith [inv_pos.mpr hq₀])
  rw [div_lt_div_iff₀ (base_pos q hg hu₀) (base_pos q hg hv₀), base, base, base, base]
  have hp := mul_pos (sub_pos.mpr hgh)
    (sub_pos.mpr (Real.rpow_lt_rpow hu₀.le huv hq₀))
  linarith only [hp]

def arcChord (q a b : ℝ) : ℝ :=
  (radius q 1 a - radius q 1 b) / (b * radius q 1 b - a * radius q 1 a)

theorem radius_scale (q : ℝ) (hz : 0 < z) (ha : 0 < a) :
    radius q (z^q) a = radius q 1 (z*a) := by
  rw [radius,radius,base,base,one_mul,Real.mul_rpow hz.le ha.le]

theorem chord_scale (hq : 1 < q) (hz : 0 < z) (ha : 0 < a) (hb : 0 < b) :
    (circle hq (Real.rpow_pos_of_pos hz q)).chord a b =
      arcChord q (z*a) (z*b) / z^(q-1) := by
  simp only [Curve.chord, circle, arcChord, radius_scale q hz ha, radius_scale q hz hb]
  rw [← sub_div, neg_sub_neg, Real.rpow_sub_one hz.ne',
    mul_assoc z b, mul_assoc z a, ← mul_sub]
  field_simp

theorem chord_shrinks (hq : 1 < q) (ha : 0 < a) (hab : a < b)
    (hu : 0 < u) (huv : u < v) :
    arcChord q (v*a) (v*b) / v^(q-1) < arcChord q (u*a) (u*b) / u^(q-1) := by
  have hv := hu.trans huv
  have hg := Real.rpow_pos_of_pos hu q
  have hh := Real.rpow_pos_of_pos hv q
  have hgh := Real.rpow_lt_rpow hu.le huv (show 0 < q by linarith)
  rw [← chord_scale hq hv ha (ha.trans hab), ← chord_scale hq hu ha (ha.trans hab)]
  exact (circle hq hg).reweight (circle hq hh) hq ha hab (density_ratio hq hg hgh)

theorem chord_scale_shift (hq : 1 < q) {A B : ℝ} (ha : 0 < a) (hab : a < b)
    (hAB : A < B) (haA : a < A) (hbB : b < B) (hu : 0 < u) (huv : u < v) :
    arcChord q (v*a) (v*b) / v^(q-1) < arcChord q (u*A) (u*B) / u^(q-1) := by
  refine (chord_shrinks hq ha hab hu huv).trans ?_
  rw [← chord_scale hq hu ha (ha.trans hab),
    ← chord_scale hq hu (ha.trans haA) (ha.trans hab |>.trans hbB)]
  exact (circle hq (Real.rpow_pos_of_pos hu q)).shift hq ha hab hAB haA hbB

end TwoIndicators
