import TwoStrips.Hankel
import TwoStrips.Heights

/-!
# From a minimum-cost relation to a nonsingular Hankel block
-/

open Polynomial Real
open scoped Polynomial

namespace TwoStrips
noncomputable section

variable {r k a b D : ℕ} {p f : ℤ[X]} {U : ℤ} {z : ℝ} {x : ℕ → ℝ}

structure LeastRelation (a b : ℕ) (U : ℤ) (p : ℤ[X]) : Prop where
  ne : p ≠ 0
  divides : (b : ℤ) ∣ p.eval U
  minimal : ∀ f : ℤ[X], f ∣ p → (b : ℤ) ∣ f.eval U → weight a p ≤ weight a f

theorem int_leading_bound (f : ℤ[X]) :
    |(f.leadingCoeff : ℝ)| ≤ (complexPoly f).mahlerMeasure := by
  have h := (complexPoly f).leading_coeff_le_mahlerMeasure
  unfold complexPoly at h
  rw [leadingCoeff_map_of_injective (f := Int.castRingHom ℂ) Int.cast_injective] at h
  simpa only [complexPoly, Int.coe_castRingHom, Complex.norm_intCast] using h

theorem int_mahler_lower (hf : f ≠ 0) : 1 ≤ (complexPoly f).mahlerMeasure := by
  refine le_trans ?_ (int_leading_bound f)
  exact_mod_cast Int.one_le_abs (leadingCoeff_ne_zero.mpr hf)

theorem weight_mul (a : ℕ) (hp : p ≠ 0) (hf : f ≠ 0) :
    weight a (p*f) = weight a p + weight a f := by
  have hpM := int_mahler_lower hp
  have hfM := int_mahler_lower hf
  have he : complexPoly (p*f) = complexPoly p * complexPoly f := Polynomial.map_mul _
  unfold weight
  rw [he, natDegree_mul hp hf, mahlerMeasure_mul, Real.log_mul (by linarith) (by linarith)]
  push_cast
  ring

theorem weight_pos (ha : 2 ≤ a) (hf : f ≠ 0) (hdeg : 0 < f.natDegree) :
    0 < weight a f := by
  have hs : 0 < scale a := by linarith [scale_ge_one ha]
  unfold weight
  exact add_pos_of_pos_of_nonneg (by positivity) (Real.log_nonneg (int_mahler_lower hf))

theorem LeastRelation.no_factor (h : LeastRelation a b U p)
    (ha : 2 ≤ a) (hdeg : f.natDegree < p.natDegree) (hdiv : f ∣ p)
    (hf : (b : ℤ) ∣ f.eval U) : False := by
  obtain ⟨g, hg⟩ := hdiv
  have hne : f*g ≠ 0 := hg ▸ h.ne
  have hf₀ := left_ne_zero_of_mul hne
  have hg₀ := right_ne_zero_of_mul hne
  have hw := h.minimal f (hg.symm ▸ dvd_mul_right f g) hf
  rw [hg, natDegree_mul hf₀ hg₀] at hdeg
  rw [hg, weight_mul a hf₀ hg₀] at hw
  linarith [weight_pos ha hg₀ (by omega)]

theorem LeastRelation.eval_ne (h : LeastRelation a b U p)
    (ha : 2 ≤ a) {c : ℤ} (hc : IsCoprime (b : ℤ) (U-c)) : p.eval c ≠ 0 := by
  intro he
  obtain ⟨g, hg⟩ := (dvd_iff_isRoot.mpr (show p.IsRoot c from he))
  have hf : (X - C c)*g ≠ 0 := hg ▸ h.ne
  have hd : g.natDegree < p.natDegree := by
    rw [hg, natDegree_mul (left_ne_zero_of_mul hf) (right_ne_zero_of_mul hf), natDegree_X_sub_C]
    omega
  apply h.no_factor ha hd (hg.symm ▸ dvd_mul_left g (X-C c))
  have hdiv := h.divides
  rw [hg, eval_mul, eval_sub, eval_X, eval_C] at hdiv
  exact hc.dvd_of_dvd_mul_left hdiv

theorem Represents.first_relation (h : Represents U z x) (hdeg : p.natDegree ≤ r)
    (hfirst : moment r x p 0 = 0) : IntegralReal (((p.eval U : ℤ) : ℝ)*z) := by
  obtain ⟨c,hc⟩ := h.residue hdeg 0
  unfold moment at hfirst
  rw [hfirst, pow_zero, one_mul, zero_sub] at hc
  exact ⟨-c, by rw [Int.cast_neg, ← hc, neg_neg]⟩

theorem LeastRelation.primitive (h : LeastRelation a b U p)
    (hx : Represents U z x)
    (hz : ∀ t : ℤ, IntegralReal ((t : ℝ)*z) → (b : ℤ) ∣ t)
    (hfirst : moment p.natDegree x p 0 = 0) : p.IsPrimitive := by
  rw [isPrimitive_iff_isUnit_of_C_dvd]
  rintro c ⟨g, hg⟩
  have hne : C c * g ≠ 0 := hg ▸ h.ne
  have hc₀ := C_ne_zero.mp (left_ne_zero_of_mul hne)
  have hg₀ := right_ne_zero_of_mul hne
  have hd : p.natDegree = g.natDegree := by rw [hg, natDegree_C_mul hc₀]
  have hm : moment p.natDegree x g 0 = 0 := by
    have he := hfirst
    conv_lhs at he => arg 3; rw [hg]
    rw [moment_constant] at he
    exact (mul_eq_zero.mp he).resolve_left (by exact_mod_cast hc₀)
  have hw := h.minimal g (hg.symm ▸ dvd_mul_left g (C c)) (hz _ (hx.first_relation hd.ge hm))
  rw [hg, weight_mul a (C_ne_zero.mpr hc₀) hg₀] at hw
  have hlog : log (complexPoly (C c)).mahlerMeasure ≤ 0 := by
    unfold weight at hw
    rw [natDegree_C, Nat.cast_zero, zero_mul, zero_add] at hw
    linarith
  have ht := int_mahler_lower (C_ne_zero.mpr hc₀)
  have hM : (complexPoly (C c)).mahlerMeasure ≤ 1 := by
    have he := Real.exp_le_exp.mpr hlog
    rwa [Real.exp_log (by linarith), Real.exp_zero] at he
  have hb := (int_leading_bound (C c)).trans hM
  rw [leadingCoeff_C] at hb
  exact Int.isUnit_iff_abs_eq.mpr (le_antisymm (by exact_mod_cast hb) (Int.one_le_abs hc₀))

theorem LeastRelation.head (h : LeastRelation a b U p) (ha : 2 ≤ a)
    (hx : Represents U z x) (hz : ∀ t : ℤ, IntegralReal ((t : ℝ)*z) → (b : ℤ) ∣ t)
    (hr : 0 < r) (hk : 0 < k) (hD : 0 < D) (hd : IntegralReal (D*z))
    (hp : p.IsPrimitive) (hdeg : p.natDegree = r) (hrec : Recurs r k x p.coeff) :
    (headBlock r x).det ≠ 0 := by
  apply hx.horizontal_head hr hk hD hd hp hdeg hrec
  intro g _ hgd hdiv hi
  exact h.no_factor ha (hgd.trans_eq hdeg.symm) hdiv (hz _ hi)

end
end TwoStrips
