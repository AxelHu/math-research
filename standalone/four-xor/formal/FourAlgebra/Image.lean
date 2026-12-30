module

public import FourAlgebra.Lift
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

/-!
# Reading binary rank from the image of the full homomorphism

On a pair of sites it suffices to probe a vector twice, using one copy
of the source at a time. Thus the loss in the image-size exponent is
two, even though the extraction uses three blocks.
-/

namespace FourAlgebra

open Matrix

variable {n : ℕ}

def Limited (f : Operator n) (t : ℕ) : Prop :=
  Nat.card (Set.range f) ≤ 2 ^ t

/-- Leading bits of a dyadic residue are well defined after dividing
by the known power of two. -/
theorem leading_bit {a e : ℕ} (ha : e < a) {x y u v : ℤ}
    (h : ((2 ^ e * x + 2 ^ (e+1) * u : ℤ) : ZMod (2 ^ a)) =
      ((2 ^ e * y + 2 ^ (e+1) * v : ℤ) : ZMod (2 ^ a))) :
    (x : ZMod 2) = (y : ZMod 2) := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub, Int.natCast_pow] at h
  have he : (2 : ℤ) ^ (e+1) ∣ 2 ^ e * (y-x) := by
    have hd : (2 : ℤ) ^ (e+1) ∣
        (2 ^ e * y + 2 ^ (e+1) * v) - (2 ^ e * x + 2 ^ (e+1) * u) :=
      (pow_dvd_pow _ ha).trans h
    rw [mul_sub]
    rw [add_sub_add_comm] at hd
    exact (dvd_add_left (dvd_sub (dvd_mul_right _ _) (dvd_mul_right _ _))).mp hd
  rw [pow_succ] at he
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
  exact (mul_dvd_mul_iff_left (pow_ne_zero _ (by decide : (2 : ℤ) ≠ 0))).mp he

def vect (x : Fin n → ℤ) : Fin n → ZMod 2 := fun i => x i

theorem vect_mul (A : Mat n) (x : Fin n → ℤ) (r : Fin n) :
    ((A *ᵥ x) r : ZMod 2) = (binary A *ᵥ vect x) r :=
  (Int.castRingHom (ZMod 2)).map_mulVec A x r

variable {f : Operator n} {X : System n}

/-- The vector in a single output side for a single nonzero input side. -/
theorem Represents.probe (hf : Represents X f) (i j : Site)
    (a b : Side) (x : Fin n → ℤ) (r : Fin n) :
    f (reduce (input j b x)) i a r =
      ((X i j a b *ᵥ x) r : ZMod (2 ^ height i)) := by
  rw [← hf]
  simp only [reduce, eval_input]

theorem read_pick (hf : Represents X f) {i j : Site} {x y : Fin n → ℤ}
    (hxy : ∀ b, f (reduce (input j b x)) = f (reduce (input j b y))) (r : Fin n) :
    ((pick (X i j) *ᵥ x) r : ZMod (2 ^ height i)) =
      ((pick (X i j) *ᵥ y) r : ZMod (2 ^ height i)) := by
  have he (a b : Side) :
      ((X i j a b *ᵥ x) r : ZMod (2 ^ height i)) =
        ((X i j a b *ᵥ y) r : ZMod (2 ^ height i)) := by
    rw [← hf.probe, ← hf.probe, hxy]
  simp only [pick, Matrix.add_mulVec, Matrix.sub_mulVec, Pi.add_apply,
    Pi.sub_apply, Int.cast_add, Int.cast_sub, he]

theorem read_leading (hf : Represents X f) {i j : Site} {x y : Fin n → ℤ}
    (hxy : ∀ b, f (reduce (input j b x)) = f (reduce (input j b y)))
    {e : ℕ} (hd : e < height i) {A Z : Mat n}
    (he : pick (X i j) = ((2 : ℤ) ^ e) • A + ((2 : ℤ) ^ (e+1)) • Z) :
    binary A *ᵥ vect x = binary A *ᵥ vect y := by
  funext r
  rw [← vect_mul, ← vect_mul]
  have hp := read_pick (i := i) hf hxy r
  rw [he, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
    Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec] at hp
  simp only [Pi.add_apply, zsmul_eq_mul] at hp
  exact leading_bit hd hp

theorem leading_rank (hf : Represents X f) {i j : Site} {t : ℕ}
    (ht : Limited f t) {e : ℕ} (hd : e < height i) {A Z : Mat n}
    (he : pick (X i j) = ((2 : ℤ) ^ e) • A + ((2 : ℤ) ^ (e+1)) • Z) :
    (binary A).rank ≤ 2*t := by
  let L := (binary A).mulVecLin
  have hx (p : LinearMap.range L) : ∃ x : Fin n → ℤ, binary A *ᵥ vect x = p.val := by
    obtain ⟨x, hx⟩ := LinearMap.mem_range.mp p.property
    refine ⟨fun a => (x a).cast, ?_⟩
    have hv : vect (fun a => (x a).cast) = x :=
      funext fun a => ZMod.intCast_zmod_cast (x a)
    rw [hv]
    exact hx
  choose v hv using hx
  let probe : LinearMap.range L → Side → Set.range f :=
    fun p b => ⟨f (reduce (input j b (v p))), _, rfl⟩
  have hin : Function.Injective probe := by
    intro p q h
    apply Subtype.ext
    rw [← hv p, ← hv q]
    exact read_leading hf (fun b => congrArg Subtype.val (congrFun h b)) hd he
  have hcard := Nat.card_le_card_of_injective probe hin
  rw [Nat.card_fun, Module.natCard_eq_pow_finrank (K := ZMod 2),
    Nat.card_zmod, show Nat.card Side = 2 by simp [Side, Nat.card_eq_fintype_card]] at hcard
  have h := hcard.trans (Nat.pow_le_pow_left ht 2)
  rw [← pow_mul, mul_comm t, Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))] at h
  rwa [← Matrix.finrank_range_mulVecLin]

end FourAlgebra
