module

public import Mathlib.GroupTheory.Sylow
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

@[expose] public section

/-!
# Two digits in a finite abelian group with a square divisor

A section of a cyclic quotient supplies representatives for the low digit.
Only the subgroup acting on the high digit needs a homomorphic parametrization.
No choice of a splitting of the extension is made.
-/

namespace OrderedPhases.Defect

open scoped QuotientGroup

variable (p : ℕ) (Y : Type) [CommGroup Y]

/-- Coordinates adapted to a subgroup of order p. -/
structure Digits where
  low : Y → ZMod p
  high : Y → ZMod p
  pair : ZMod p → ZMod p → Y
  shift : ZMod p → Y
  low_mul : ∀ x y, low (x * y) = low x + low y
  shift_add : ∀ a b, shift (a + b) = shift a * shift b
  low_pair : ∀ a b, low (pair a b) = a
  high_pair : ∀ a b, high (pair a b) = b
  low_shift : ∀ x a, low (x * shift a) = low x
  high_shift : ∀ x a, high (x * shift a) = high x + a
  pair_shift : ∀ a b c, pair a b * shift c = pair a (b + c)

variable {p Y}

namespace Digits

/-- High coordinates are taken along the orbits of the subgroup.
The section need only be a right inverse as a map of sets. -/
theorem exists_high (C : Subgroup Y)
    (e : Multiplicative (ZMod p) ≃* C) :
    ∃ high : Y → ZMod p, ∀ x a, high (x * (e (Multiplicative.ofAdd a)).val) = high x + a := by
  classical
  choose sec hsec using QuotientGroup.mk'_surjective C
  let part (x : Y) : C := ⟨(sec (QuotientGroup.mk' C x))⁻¹ * x, QuotientGroup.eq.mp (hsec _)⟩
  refine ⟨fun x => (e.symm (part x)).toAdd, ?_⟩
  intro x a
  let y := e (Multiplicative.ofAdd a)
  have hquot : QuotientGroup.mk' C y.val = 1 :=
    (QuotientGroup.eq_one_iff (N := C) _).mpr y.property
  have hpart : part (x * y.val) = part x * y := by
    apply Subtype.ext
    change (sec (QuotientGroup.mk' C (x * y.val)))⁻¹ * (x * y.val) =
      ((sec (QuotientGroup.mk' C x))⁻¹ * x) * y.val
    rw [map_mul, hquot, mul_one, mul_assoc]
  change (e.symm (part (x * y.val))).toAdd = _
  rw [hpart, map_mul]
  change (e.symm (part x)).toAdd + (e.symm (e (Multiplicative.ofAdd a))).toAdd = _
  rw [e.symm_apply_apply]
  rfl

/-- Choose a subgroup of index p and, inside it, a subgroup of order p. -/
theorem of_square_dvd_card [Fact p.Prime] [Finite Y] (hy : p ^ 2 ∣ Nat.card Y) :
    Nonempty (Digits p Y) := by
  classical
  have hp : Nat.Prime p := Fact.out
  obtain ⟨N,hN,_⟩ := Group.IsNilpotent.exists_normal_index_eq_of_dvd_card
    ((dvd_pow_self p (by decide : 2 ≠ 0)).trans hy)
  have hdiv : p ^ 1 ∣ Nat.card N := by
    rw [pow_one]
    apply Nat.dvd_of_mul_dvd_mul_right hp.pos
    rw [← sq, ← hN, N.card_mul_index]
    rwa [hN]
  obtain ⟨C,hC,hle⟩ := Sylow.exists_subgroup_card_pow_prime_le hp N hdiv
  rw [pow_one] at hC
  have hQ : Nat.card (Y ⧸ N) = p := N.index_eq_card.symm.trans hN
  have hM : Nat.card (Multiplicative (ZMod p)) = p := Nat.card_zmod p
  let eC := mulEquivOfPrimeCardEq hM hC
  let eQ := mulEquivOfPrimeCardEq hQ hM
  let low : Y → ZMod p := fun x => (eQ (QuotientGroup.mk' N x)).toAdd
  let shift : ZMod p → Y := fun b => (eC (Multiplicative.ofAdd b) : C).val
  have hmul (x y : Y) : low (x * y) = low x + low y := by
    simp only [low, map_mul]
    rfl
  have hadd (a b : ZMod p) : shift (a + b) = shift a * shift b := by
    exact congrArg Subtype.val (map_mul eC (Multiplicative.ofAdd a) (Multiplicative.ofAdd b))
  have hlow (x : Y) (b : ZMod p) : low (x * shift b) = low x := by
    have hz : QuotientGroup.mk' N (shift b) = 1 :=
      (QuotientGroup.eq_one_iff (N := N) _).mpr (hle (eC (Multiplicative.ofAdd b)).property)
    simp only [low, map_mul, hz, mul_one]
  have honto : Function.Surjective low := by
    intro b
    obtain ⟨x,hx⟩ := QuotientGroup.mk'_surjective N (eQ.symm (Multiplicative.ofAdd b))
    refine ⟨x, ?_⟩
    simp only [low, hx, MulEquiv.apply_symm_apply]
    rfl
  choose sec hsec using honto
  obtain ⟨high,hhigh⟩ : ∃ high : Y → ZMod p, ∀ x a, high (x * shift a) = high x + a :=
    exists_high C eC
  let pair (a b : ZMod p) := sec a * shift (b - high (sec a))
  refine ⟨⟨low, high, pair, shift, hmul, hadd, ?_, ?_, hlow, hhigh, ?_⟩⟩
  · intro a b
    exact (hlow _ _).trans (hsec _)
  · intro a b
    exact (hhigh _ _).trans (add_sub_cancel _ _)
  · intro a b c
    simp only [pair, mul_assoc, ← hadd, sub_add_eq_add_sub]

theorem of_card [Fact p.Prime] [Finite Y] (hy : Nat.card Y = p ^ 2) :
    Nonempty (Digits p Y) :=
  of_square_dvd_card hy.symm.dvd

end Digits

end OrderedPhases.Defect
