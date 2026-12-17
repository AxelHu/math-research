import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Algebra of the two layers. The field intersection used to obtain
a common scalar at the two evaluation points is in the paper. -/

namespace SidonPeaks
open Polynomial

variable {E : Type*} [Field E]

/-- Recover an affine point from its projective class. -/
theorem affine_unique (L : Subfield E) {a u v c : E} (ha : a ∉ L)
    (hu : u ∈ L) (hv : v ∈ L) (hc : c ∈ L)
    (h : a + u = c * (a + v)) : u = v := by
  by_cases he : c = 1
  · rw [he, one_mul] at h
    exact add_left_cancel h
  have hn : 1 - c ≠ 0 := sub_ne_zero.mpr (Ne.symm he)
  have e : a = (c * v - u) / (1 - c) := by
    apply (eq_div_iff hn).mpr
    linear_combination h
  exact (ha (e.symm ▸ L.div_mem (L.sub_mem (L.mul_mem hc hv) hu)
    (L.sub_mem L.one_mem hc))).elim

/-- Sidon uniqueness on the line, including repeated factors. -/
theorem affine_sidon (L : Subfield E) {a u v w z : E} (ha : a ∉ L)
    (hu : u ∈ L) (hv : v ∈ L) (hw : w ∈ L) (hz : z ∈ L)
    (h : (a + u) * (a + v) = (a + w) * (a + z)) :
    (u = w ∧ v = z) ∨ (u = z ∧ v = w) := by
  have hs : u + v = w + z := by
    by_contra hn
    have e : a = (w * z - u * v) / (u + v - (w + z)) := by
      apply (eq_div_iff (sub_ne_zero.mpr hn)).mpr
      linear_combination h
    apply ha
    rw [e]
    exact L.div_mem (L.sub_mem (L.mul_mem hw hz) (L.mul_mem hu hv))
      (L.sub_mem (L.add_mem hu hv) (L.add_mem hw hz))
  have he : (u - w) * (u - z) = 0 := by
    linear_combination (u + a) * hs - h
  rcases mul_eq_zero.mp he with e | e
  · have hw' := sub_eq_zero.mp e
    rw [hw'] at hs
    exact .inl ⟨hw', add_left_cancel hs⟩
  · have hz' := sub_eq_zero.mp e
    rw [hz', add_comm w z] at hs
    exact .inr ⟨hz', add_left_cancel hs⟩

variable {K : Type*} [Field K] [Algebra K E]

/-- A monic quadratic is already determined by its value at a cubic
point up to a nonzero scalar in the ground field. -/
theorem cubic_tag {β : E} (hb : (minpoly K β).natDegree = 3)
    {P R : K[X]} (p : P.Monic) (r : R.Monic)
    (dp : P.natDegree = 2) (dr : R.natDegree = 2)
    (c : K) (ev : aeval β P = algebraMap K E c * aeval β R) :
    P = R ∧ c = 1 := by
  have d : minpoly K β ∣ P - C c * R :=
    minpoly.dvd K β (by rw [map_sub, aeval_mul, aeval_C, ev, sub_self])
  have h : P - C c * R = 0 := by
    by_contra hn
    have le := natDegree_le_of_dvd d hn
    have up := natDegree_sub_le P (C c * R)
    have cr := natDegree_C_mul_le c R
    omega
  have he := sub_eq_zero.mp h
  have m := p.coeff_natDegree
  rw [dp, he, coeff_C_mul, ← dr, r.coeff_natDegree, mul_one] at m
  exact ⟨by simpa [m] using he, m⟩

/-- The compulsory line through the omitted quadratic at the old end. -/
theorem through_minpoly {a : E} (ha : (minpoly K a).natDegree = 2)
    {P R : K[X]} (p : P.Monic) (r : R.Monic)
    (dp : P.natDegree = 2) (dr : R.natDegree = 2)
    (c : K) (ev : aeval a P = algebraMap K E c * aeval a R) :
    P - C c * R = C (1 - c) * minpoly K a := by
  have na : minpoly K a ≠ 0 := by
    intro e
    simp [e] at ha
  have ma := minpoly.monic (minpoly.ne_zero_iff.mp na)
  have d : minpoly K a ∣ P - C c * R :=
    minpoly.dvd K a (by rw [map_sub, aeval_mul, aeval_C, ev, sub_self])
  have h := eq_mul_leadingCoeff_of_monic_of_dvd_of_natDegree_le ma d (by
    have h₁ := natDegree_sub_le P (C c * R)
    have h₂ := natDegree_C_mul_le c R
    omega)
  have t := congrArg (fun f : K[X] => f.coeff 2) h
  dsimp only at t
  rw [coeff_sub, coeff_C_mul, coeff_mul_C, ← dp, p.coeff_natDegree,
    dp, ← dr, r.coeff_natDegree, dr, ← ha, ma.coeff_natDegree, one_mul, mul_one] at t
  rw [← t] at h
  exact h.trans (mul_comm _ _)

/-- Two evaluations determine a product up to the common scalar.
The degrees five and four are essential here. -/
theorem evaluation_product {a β : E} (ha : (minpoly K a).natDegree = 2)
    (hb : (minpoly K β).natDegree = 3)
    {P R : K[X]} (p : P.Monic) (r : R.Monic)
    (dp : P.natDegree = 4) (dr : R.natDegree = 4)
    (c : K) (ev₁ : aeval β P = algebraMap K E c * aeval β R)
    (ev₂ : aeval a P = algebraMap K E c * aeval a R) : P = R ∧ c = 1 := by
  have na : minpoly K a ≠ 0 := by
    intro e
    simp [e] at ha
  have nb : minpoly K β ≠ 0 := by
    intro e
    simp [e] at hb
  have cop : IsCoprime (minpoly K β) (minpoly K a) := by
    apply (minpoly.irreducible (minpoly.ne_zero_iff.mp nb)).coprime_iff_not_dvd.mpr
    intro h
    have w := natDegree_le_of_dvd h na
    omega
  have d : minpoly K β * minpoly K a ∣ P - C c * R := by
    apply cop.mul_dvd
    · exact minpoly.dvd K β (by rw [map_sub, aeval_mul, aeval_C, ev₁, sub_self])
    · exact minpoly.dvd K a (by rw [map_sub, aeval_mul, aeval_C, ev₂, sub_self])
  have h : P - C c * R = 0 := by
    by_contra hn
    have le := natDegree_le_of_dvd d hn
    rw [natDegree_mul nb na] at le
    have up := natDegree_sub_le P (C c * R)
    have cr := natDegree_C_mul_le c R
    omega
  have he := sub_eq_zero.mp h
  have m := p.coeff_natDegree
  rw [dp, he, coeff_C_mul, ← dr, r.coeff_natDegree, mul_one] at m
  exact ⟨by simpa [m] using he, m⟩

/-- Once evaluation ratios in the two subfields agree in their
intersection, the two irreducible factors are unique up to order. -/
theorem quadratic_sidon {a β : E} (ha : (minpoly K a).natDegree = 2)
    (hb : (minpoly K β).natDegree = 3)
    {P R U V : K[X]} (p : P.Monic) (r : R.Monic)
    (u : U.Monic) (v : V.Monic) (pi : Irreducible P)
    (dp : P.natDegree = 2) (dr : R.natDegree = 2)
    (du : U.natDegree = 2) (dv : V.natDegree = 2)
    (c : K) (ev₁ : aeval β (P * R) = algebraMap K E c * aeval β (U * V))
    (ev₂ : aeval a (P * R) = algebraMap K E c * aeval a (U * V)) :
    (P = U ∧ R = V) ∨ (P = V ∧ R = U) := by
  have e := (evaluation_product ha hb (p.mul r) (u.mul v)
    (by rw [natDegree_mul p.ne_zero r.ne_zero, dp, dr])
    (by rw [natDegree_mul u.ne_zero v.ne_zero, du, dv]) c ev₁ ev₂).1
  rcases pi.prime.dvd_mul.mp (show P ∣ U * V from e ▸ dvd_mul_right P R) with h | h
  · have hu := eq_of_monic_of_dvd_of_natDegree_le p u h (by omega)
    rw [hu] at e
    exact .inl ⟨hu.symm, mul_left_cancel₀ p.ne_zero e⟩
  · have hv := eq_of_monic_of_dvd_of_natDegree_le p v h (by omega)
    rw [hv, mul_comm U P] at e
    exact .inr ⟨hv.symm, mul_left_cancel₀ p.ne_zero e⟩

end SidonPeaks
