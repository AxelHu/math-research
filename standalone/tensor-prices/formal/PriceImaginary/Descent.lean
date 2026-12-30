module
public import PriceImaginary.Roots
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.Tactic.Ring

/-!
# Descent of the affine witness

The quadratic extension need not be specified. The descent argument
uses only the fixed field of the q-power endomorphism. The final
construction will adjoin a square root of the prescribed nonsquare.
-/

@[expose] public section

namespace PhasePrices.Imaginary.Affine

open Polynomial Roots

variable {K E : Type*} [Field K] [Fintype K] [Field E] [Algebra K E]

local notation "ι" => algebraMap K E
local notation "φ" => FiniteField.frobeniusAlgHom K E

theorem descend {a : E} (ha : φ a = a) : a ∈ Set.range ι := by
  have hq : 1 < Fintype.card K := Fintype.one_lt_card
  have hroot : a ∈ (map ι (X ^ Fintype.card K - X)).roots := by
    apply (mem_roots _).mpr
    · simpa only [IsRoot.def, Polynomial.map_sub, Polynomial.map_pow, map_X,
        eval_sub, eval_pow, eval_X, sub_eq_zero] using show a ^ Fintype.card K = a from ha
    · apply (Polynomial.map_ne_zero_iff (ι).injective).mpr
      apply ne_zero_of_natDegree_gt (n := 1)
      rwa [natDegree_X_pow_sub_X hq]
  rw [← roots_map_of_injective_of_card_eq_natDegree (ι).injective
    (by rw [FiniteField.roots_X_pow_card_sub_X, natDegree_X_pow_sub_X hq,
      ← Finset.card_def, Finset.card_univ])] at hroot
  obtain ⟨b,_,hb⟩ := Multiset.mem_map.mp hroot
  exact ⟨b,hb⟩

theorem descend_poly {P : E[X]} (h : P.map (φ).toRingHom = P) :
    ∃ p : K[X], p.map ι = P := by
  apply (mem_lifts P).mp
  apply (lifts_iff_coeff_lifts P).mpr
  intro n
  apply descend
  change (φ).toRingHom (P.coeff n) = _
  rw [← coeff_map, h]

/-- Parameters independent of the chosen model of the quadratic field. -/
structure Data (K E : Type*) [Field K] [Fintype K] [Field E] [Algebra K E]
    (D : K) (s k : ℕ) where
  size : Fintype.card K + 1 = 2 * (s*k)
  gap : 2*s + 1 < s*k
  rows : 3 ≤ k
  nonSquare : ¬ IsSquare D
  θ : E
  square : θ ^ 2 = algebraMap K E D
  ζ : E
  primitive : IsPrimitiveRoot ζ (2 * (s*k))

namespace Data

variable {D : K} {s k : ℕ} (d : Data K E D s k)

include d

theorem outside (t : K) : ι t ≠ d.θ := by
  intro he
  exact d.nonSquare ⟨t, (ι).injective (by rw [map_mul, he, ← sq, d.square])⟩

theorem θ_ne : d.θ ≠ 0 := by simpa using (d.outside 0).symm

theorem flip : φ d.θ = -d.θ := by
  apply (eq_or_eq_neg_of_sq_eq_sq _ _ ?_).resolve_left
  · intro he
    obtain ⟨b,hb⟩ := descend he
    exact d.outside b hb
  · rw [← map_pow, d.square, AlgHom.commutes]

theorem s_pos : 0 < s := by
  have h := d.gap
  by_contra! h'
  simp [Nat.eq_zero_of_le_zero h'] at h

theorem sk_pos : 0 < 2 * (s*k) := by
  rw [← d.size]
  exact Nat.succ_pos _

theorem cast_ne : ((2: E) * (s : E)) * (k : E) ≠ 0 := by
  let : NeZero (2 * (s*k)) := ⟨d.sk_pos.ne'⟩
  simpa [mul_assoc] using d.primitive.neZero'.out

theorem two_ne : (2 : E) ≠ 0 := (left_ne_zero_of_mul (left_ne_zero_of_mul d.cast_ne))

theorem e_ne : ((2*s : ℕ) : E) ≠ 0 := by
  simpa using left_ne_zero_of_mul d.cast_ne

theorem k_ne : (k : E) ≠ 0 := right_ne_zero_of_mul d.cast_ne

theorem invert {a : E} (ha : a ^ (2 * (s*k)) = 1) (hn : a ≠ 0) : φ a = a⁻¹ := by
  change a ^ Fintype.card K = a⁻¹
  apply mul_right_cancel₀ hn
  rw [← pow_succ, d.size, ha, inv_mul_cancel₀ hn]

def r : E := d.ζ ^ s

theorem hr : IsPrimitiveRoot d.r (2*k) := d.primitive.pow d.sk_pos (by ring)

theorem r_ne : d.r ≠ 0 := d.hr.ne_zero (by have := d.rows; omega)

theorem invert_r : φ d.r = d.r⁻¹ := by
  apply d.invert _ d.r_ne
  rw [show 2*(s*k) = (2*k)*s by ring, pow_mul, d.hr.pow_eq_one, one_pow]

theorem invert_z (z : GroupOf E k) : φ (val z) = (val z)⁻¹ := by
  apply d.invert _ (val_ne z)
  rw [show 2*(s*k) = k*(2*s) by ring, pow_mul, val_pow, one_pow]

/-- This choice of coefficient satisfies the required twisted
Frobenius relation without a separate existence argument. -/
def γ : E := 1 + d.r⁻¹

theorem γ_ne : d.γ ≠ 0 := by
  intro he
  have hr : d.r = -1 := by
    have ht := congrArg (· * d.r) he
    change (1 + d.r⁻¹)*d.r = 0 * d.r at ht
    rw [add_mul, one_mul, inv_mul_cancel₀ d.r_ne, zero_mul] at ht
    exact eq_neg_of_add_eq_zero_left ht
  have hdiv := d.hr.dvd_of_pow_eq_one (2 : ℕ) (by rw [hr]; simp)
  have hle := Nat.le_of_dvd (by decide : 0 < 2) hdiv
  have := d.rows
  omega

theorem twist : φ d.γ = d.r * d.γ := by
  rw [γ, map_add, map_one, map_inv₀, d.invert_r, inv_inv, mul_add, mul_one,
    mul_inv_cancel₀ d.r_ne, add_comm]

end Data

end PhasePrices.Imaginary.Affine
