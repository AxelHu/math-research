module
public import PriceImaginary.Recovery
public import Mathlib.RingTheory.Polynomial.Basic

/-!
# The affine alphabet and its marked line

The underlying vector space is the full set of polynomials of
degree at most 2s. The hit function is the characteristic function
of the span of (X² − D)^s, as in the affine construction.
-/

@[expose] public section

namespace PhasePrices.Imaginary.Affine

open Polynomial

variable {K : Type*} [Field K] {s : ℕ}

abbrev Alphabet (K : Type*) [Field K] (s : ℕ) := ↥(degreeLT K (2*s+1))

noncomputable scoped instance enum [Fintype K] : Fintype (Alphabet K s) :=
  Fintype.ofEquiv _ (degreeLTEquiv K (2*s+1)).toEquiv.symm

theorem card_alphabet [Fintype K] :
    Fintype.card (Alphabet K s) = Fintype.card K ^ (2*s+1) := by
  rw [Fintype.card_congr (degreeLTEquiv K (2*s+1)).toEquiv, Fintype.card_fun, Fintype.card_fin]

theorem mem_alphabet {P : K[X]} :
    P ∈ degreeLT K (2*s+1) ↔ P.natDegree ≤ 2*s := by
  by_cases h : P = 0
  · simp [h]
  · rw [mem_degreeLT, ← natDegree_lt_iff_degree_lt h, Nat.lt_succ_iff]

theorem bounded (P : Alphabet K s) : P.val.natDegree ≤ 2*s :=
  mem_alphabet.mp P.property

noncomputable def readout (t : K) : Alphabet K s →ₗ[K] K where
  toFun P := P.val.eval t
  map_add' _ _ := eval_add
  map_smul' c P := eval_smul c P.val t

noncomputable def coeffOne : Alphabet K s →ₗ[K] K :=
  (lcoeff K 1).comp (degreeLT K (2*s+1)).subtype

noncomputable def base (D : K) (s : ℕ) : Alphabet K s :=
  ⟨(X ^ 2 - C D) ^ s, mem_alphabet.mpr (by
    rw [natDegree_pow, natDegree_X_pow_sub_C, mul_comm])⟩

theorem base_ne (D : K) (s : ℕ) : base D s ≠ 0 := by
  have h : (X ^ 2 - C D) ≠ 0 :=
    ne_zero_of_natDegree_gt (n := 0) (by rw [natDegree_X_pow_sub_C]; decide)
  exact fun he => pow_ne_zero s h (congrArg Subtype.val he)

noncomputable def line (D : K) (s : ℕ) : Submodule K (Alphabet K s) := K ∙ base D s

theorem line_card [Fintype K] (D : K) (s : ℕ) :
    Nat.card (line D s) = Fintype.card K := by
  let : Fintype (line D s) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := K),
    line, finrank_span_singleton (base_ne D s), pow_one]

theorem base_linear_zero (D : K) (s : ℕ) : ((X ^ 2 - C D) ^ s).coeff 1 = 0 := by
  induction s with
  | zero => simp [Polynomial.coeff_one]
  | succ s ih =>
    have h : Finset.antidiagonal 1 = {(0,1),(1,0)} := by decide +kernel
    rw [pow_succ, coeff_mul, h]
    simp [coeff_X_pow, coeff_C, ih]

theorem line_linear_zero (D : K) (P : Alphabet K s) (h : P ∈ line D s) :
    coeffOne P = 0 := by
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp h
  rw [map_smul, show coeffOne (base D s) = 0 from base_linear_zero D s, smul_zero]

end PhasePrices.Imaginary.Affine
