module

public import FourAlgebra.Realize
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# The actual mixed-order pairing

Represent pairing values with common denominator 2^10. The diagonal star
equation on the full finite group gives exactly the signed block conditions
used by the extractor. No nondegeneracy assumption is required here.
-/

namespace FourAlgebra

open Matrix

abbrev Phase := ZMod (2 ^ 10)
abbrev RingAt (i : Site) := ZMod (2 ^ height i)

variable {n : ℕ}

def sign (a : Side) : ℤ := if a = 0 then 1 else -1

theorem sign_mul (a b : Side) : sign a * sign b = if a = b then 1 else -1 := by
  fin_cases a <;> fin_cases b <;> decide

def weight (i : Site) : ℤ := 2 ^ (10 - height i)

theorem weight_mul (i : Site) : weight i * 2 ^ height i = (2 : ℤ) ^ 10 := by
  unfold weight
  rw [← pow_add, Nat.sub_add_cancel]
  unfold height
  omega

def embed (i : Site) (x : RingAt i) : Phase := ((weight i * x.cast : ℤ) : Phase)

theorem embed_cast (i : Site) (x : ℤ) :
    embed i (x : RingAt i) = ((weight i * x : ℤ) : Phase) := by
  unfold embed
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub, ← mul_sub]
  have h := (ZMod.intCast_eq_intCast_iff_dvd_sub _ x (2 ^ height i)).mp
    (ZMod.intCast_zmod_cast (x : RingAt i))
  simp only [Int.natCast_pow, Nat.cast_ofNat] at h ⊢
  rw [← weight_mul i]
  exact mul_dvd_mul_left _ h

theorem embed_add (i : Site) (x y : RingAt i) :
    embed i (x+y) = embed i x + embed i y := by
  let a : ℤ := x.cast
  let b : ℤ := y.cast
  have hx : (a : RingAt i) = x := ZMod.intCast_zmod_cast x
  have hy : (b : RingAt i) = y := ZMod.intCast_zmod_cast y
  rw [← hx, ← hy, ← Int.cast_add, embed_cast, embed_cast, embed_cast, mul_add, Int.cast_add]

theorem embed_injective (i : Site) : Function.Injective (embed i) := by
  intro x y h
  rw [← ZMod.intCast_zmod_cast x, ← ZMod.intCast_zmod_cast y,
    ZMod.intCast_eq_intCast_iff_dvd_sub, Int.natCast_pow]
  unfold embed at h
  simp only [ZMod.intCast_eq_intCast_iff_dvd_sub, Int.natCast_pow, Nat.cast_ofNat] at h
  rw [← weight_mul i, ← mul_sub] at h
  exact (mul_dvd_mul_iff_left (show weight i ≠ 0 by unfold weight; positivity)).mp h

theorem embed_zero (i : Site) : embed i 0 = 0 := by
  simpa using embed_cast i 0

def localPair (H : Mat n) (i : Site) (x y : Space n) : RingAt i :=
  ∑ a, (sign a : RingAt i) *
    (x i a ⬝ᵥ H.map (Int.castRingHom (RingAt i)) *ᵥ y i a)

def pairing (H : Mat n) (x y : Space n) : Phase :=
  ∑ i, embed i (localPair H i x y)

def StarEquation (H : Mat n) (f : Operator n) : Prop :=
  ∀ x y, pairing H (f x) y + pairing H x (f y) = pairing H x y

theorem pair_raw (H : Mat n) (u v : Raw n) :
    pairing H (reduce u) (reduce v) =
      ∑ i, embed i (((∑ a, sign a * (u i a ⬝ᵥ H *ᵥ v i a)) : ℤ) : RingAt i) := by
  unfold pairing localPair
  refine Finset.sum_congr rfl fun i _ => congrArg (embed i) ?_
  simp only [dotProduct, Matrix.mulVec, reduce, Matrix.map_apply, Int.cast_sum, Int.cast_mul]
  rfl

theorem pair_left (H : Mat n) (i : Site) (a : Side) (r : Fin n) (v : Raw n) :
    pairing H (reduce (basis i a r)) (reduce v) =
      embed i ((sign a * (H *ᵥ v i a) r : ℤ) : RingAt i) := by
  rw [pair_raw, Finset.sum_eq_single i]
  · fin_cases a <;> simp [basis, input, single_dotProduct]
  · intro j _ hj
    simp [basis, input, Pi.single_eq_of_ne hj, embed_zero]
  · simp

theorem pair_right (H : Mat n) (i : Site) (b : Side) (s : Fin n) (u : Raw n) :
    pairing H (reduce u) (reduce (basis i b s)) =
      embed i ((sign b * (u i b ᵥ* H) s : ℤ) : RingAt i) := by
  rw [pair_raw, Finset.sum_eq_single i]
  · fin_cases b <;> simp [basis, input, Matrix.dotProduct_mulVec]
  · intro j _ hj
    simp [basis, input, Pi.single_eq_of_ne hj, embed_zero]
  · simp

theorem pair_basis (H : Mat n) (i : Site) (a b : Side) (r s : Fin n) :
    pairing H (reduce (basis i a r)) (reduce (basis i b s)) =
      embed i ((sign a * twice H a b r s : ℤ) : RingAt i) := by
  rw [pair_left]
  by_cases h : a = b
  · subst a
    simp [basis, input, twice]
  · simp [basis, input, twice, h]

theorem pair_eval_left (H : Mat n) (T : System n) (i : Site) (a b : Side)
    (r s : Fin n) :
    pairing H (reduce (eval T (basis i a r))) (reduce (basis i b s)) =
      embed i ((sign b * ((T i i b a)ᵀ * H) r s : ℤ) : RingAt i) := by
  rw [pair_right]
  simp only [basis, eval_input, Matrix.mulVec_single_one]
  rfl

theorem pair_eval_right (H : Mat n) (T : System n) (i : Site) (a b : Side)
    (r s : Fin n) :
    pairing H (reduce (basis i a r)) (reduce (eval T (basis i b s))) =
      embed i ((sign a * (H * T i i a b) r s : ℤ) : RingAt i) := by
  rw [pair_left]
  simp only [basis, eval_input, Matrix.mulVec_single_one]
  rfl

theorem StarEquation.diagonal {H : Mat n} {T : System n} {f : Operator n}
    (hs : StarEquation H f) (hf : Represents T f) :
    SymplecticDiagonal H T := by
  intro i
  refine deep_block fun a b r s => ?_
  have he := hs (reduce (basis i a r)) (reduce (basis i b s))
  rw [← hf, ← hf, pair_eval_left, pair_eval_right, pair_basis, ← embed_add] at he
  have h := embed_injective i he
  have hz := congrArg (fun x : RingAt i => (sign a : RingAt i) * x) h
  rw [← Int.cast_add, ← Int.cast_mul, ← Int.cast_mul, mul_add, ← mul_assoc, ← mul_assoc,
    ← mul_assoc, sign_mul a b, sign_mul a a, ite_eq_left rfl, one_mul, one_mul] at hz
  simp only [Matrix.sub_apply, Matrix.add_apply, twice, Matrix.mul_diagonal,
    Matrix.diagonal_mul, signedTranspose, Matrix.of_apply]
  rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_pow, Nat.cast_ofNat] at hz
  by_cases hab : a = b
  · simpa only [ite_eq_left hab, one_mul, twice] using hz
  · simpa only [ite_eq_right hab, neg_one_mul, Matrix.neg_mul, Matrix.neg_apply, twice] using hz

end FourAlgebra
