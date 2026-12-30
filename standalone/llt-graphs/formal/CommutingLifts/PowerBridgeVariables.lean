module
public import CommutingLifts.PowerBridgeTwoTests

/-!
# One-variable translations and regular pairs over a polynomial ring
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace PowerBridge

open Finset
open scoped Classical

namespace Charts

open MvPolynomial

variable {R σ : Type*} [CommRing R]

theorem inject (w : R) (hw : ∀ x y, w*x = w*y → x = y)
    (p q : MvPolynomial σ R) (h : C w * p = C w * q) : p = q := by
  apply MvPolynomial.ext
  intro m
  exact hw _ _ (by rw [← coeff_C_mul, ← coeff_C_mul, h])

theorem mod_regular (w z : R)
    (hz : ∀ c, z*c ∈ Ideal.span {w} → c ∈ Ideal.span {w})
    (p : MvPolynomial σ R) (h : C z * p ∈ Ideal.span {C w}) :
    p ∈ Ideal.span {C w} := by
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp h
  rw [p.as_sum]
  refine Submodule.sum_mem _ fun m _ => ?_
  have hdiv := hz (p.coeff m) (Ideal.mem_span_singleton.mpr
    ⟨q.coeff m, by rw [← coeff_C_mul, ← coeff_C_mul, hq]⟩)
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hdiv
  exact Ideal.mem_span_singleton.mpr ⟨monomial m r, by rw [hr, C_mul_monomial]⟩

variable [DecidableEq σ]

def translate (i : σ) : MvPolynomial σ R →+* Polynomial (MvPolynomial σ R) :=
  eval₂Hom (Polynomial.C.comp C) fun j =>
    Polynomial.C (X j) + if j = i then Polynomial.X else 0

@[simp] theorem on_coeff (i : σ) (a : R) :
    translate i (C a) = Polynomial.C (C a) := by
  simp [translate]

@[simp] theorem on_var (i j : σ) :
    translate i (X j : MvPolynomial σ R) =
    Polynomial.C (X j) + if j = i then Polynomial.X else 0 := by
  simp [translate]

theorem constant (i : σ) (p : MvPolynomial σ R) :
    (translate i p).coeff 0 = p := by
  rw [Polynomial.coeff_zero_eq_eval_zero]
  induction p using MvPolynomial.induction_on with
  | C k => simp
  | add p q hp hq => rw [map_add, Polynomial.eval_add, hp, hq]
  | mul_X p j ih =>
    rw [map_mul, Polynomial.eval_mul, ih, on_var]
    split <;> simp

theorem along_constant (i : σ) (w : R)
    (p : MvPolynomial σ R) (hp : p ∈ Ideal.span {C w}) :
    (translate i p).map (Ideal.Quotient.mk (Ideal.span {C w})) = 0 := by
  obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hp
  have he : Ideal.Quotient.mk (Ideal.span {C w}) (C w : MvPolynomial σ R) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (dvd_refl _))
  rw [map_mul, on_coeff, Polynomial.map_mul, Polynomial.map_C, he, map_zero, zero_mul]

end Charts

end PowerBridge

end
end CommutingLifts
