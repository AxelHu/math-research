import CayleyGame.Realize

/-!
# Binary arrays from a pairing

Any biadditive binary pairing anisotropic on the involutions gives
a passing word. Free inverse pairs can be oriented arbitrarily.
No commutativity of the ambient group is needed.
-/

namespace CayleyGame

variable {H : Type*} [Group H]

structure BinaryPairing (H : Type*) [Group H] where
  b : H → H → ZMod 2
  left : ∀ x y z, b (x*y) z = b x z + b y z
  right : ∀ x y z, b x (y*z) = b x y + b x z
  diag : ∀ d, d^2 = 1 → d ≠ 1 → b d d = 1

namespace BinaryPairing

variable (B : BinaryPairing H)

lemma inv_left (x y : H) : B.b x⁻¹ y = B.b x y := by
  have he := B.left x⁻¹ x y
  have hh := B.left 1 x y
  rw [one_mul] at hh
  rw [inv_mul_cancel, add_right_cancel (hh.symm.trans (zero_add _).symm)] at he
  exact (eq_neg_of_add_eq_zero_left he.symm).trans (CharTwo.neg_eq _)

lemma inv_right (x y : H) : B.b x y⁻¹ = B.b x y := by
  have he := B.right x y⁻¹ y
  have hh := B.right x 1 y
  rw [one_mul] at hh
  rw [inv_mul_cancel, add_right_cancel (hh.symm.trans (zero_add _).symm)] at he
  exact (eq_neg_of_add_eq_zero_left he.symm).trans (CharTwo.neg_eq _)

variable [Fintype H]

lemma orientation : ∃ a : H → ZMod 2, ∀ d, d ≠ 1 → a d + a d⁻¹ = 1 - B.b d d := by
  let r := Fintype.equivFin H
  refine ⟨fun d => if r d < r d⁻¹ then 1 - B.b d d else 0, ?_⟩
  intro d hd
  rcases lt_trichotomy (r d) (r d⁻¹) with h | h | h
  · simp [h, not_lt.mpr h.le]
  · have hs : d^2 = 1 := by rw [pow_two, mul_eq_one_iff_eq_inv]; exact r.injective h
    rw [B.diag d hs hd]
    simp only [inv_inv, h, lt_self_iff_false, ↓reduceIte, add_zero, sub_self]
  · simp [h, not_lt.mpr h.le, B.inv_left, B.inv_right]

include B in
theorem system {k : ℤ} (hk : Odd k) : Nonempty (ResidueSystem H 2 k) := by
  obtain ⟨a, ha⟩ := B.orientation
  have h1 : (k : ZMod 2)^2 = 1 := by rw [Normalized.odd_cast hk, one_pow]
  refine ⟨{
    A := fun i j => B.b i (j*i⁻¹) + a (j*i⁻¹)
    D := fun i j => 1 + B.b (j*i⁻¹) i + a (j*i⁻¹)
    B := B.b
    even_swap := ?_
    odd_swap := ?_
    cross := ?_ }⟩
  · intro i j hij
    let d := j*i⁻¹
    have hd : d ≠ 1 := mt mul_inv_eq_one.mp hij.symm
    have he : i*j⁻¹ = d⁻¹ := by simp [d]
    have hj : B.b d d = B.b j d + B.b i d :=
      (B.left j i⁻¹ d).trans (by rw [B.inv_left])
    rw [he, B.inv_right, h1]
    change B.b i d + a d + (B.b j d + a d⁻¹) = 1
    linear_combination ha d hd - hj
  · intro i j hij
    let d := j*i⁻¹
    have hd : d ≠ 1 := mt mul_inv_eq_one.mp hij.symm
    have he : i*j⁻¹ = d⁻¹ := by simp [d]
    have hj : B.b d d = B.b d j + B.b d i :=
      (B.right d j i⁻¹).trans (by rw [B.inv_right])
    rw [he, B.inv_left, h1]
    change 1 + B.b d i + a d + (1 + B.b d j + a d⁻¹) = 1
    linear_combination ha d hd - hj + CharTwo.add_self_eq_zero (1 : ZMod 2)
  · intro i u d _
    rw [mul_inv_cancel_right, mul_inv_cancel_right, B.left, B.right, h1]
    linear_combination CharTwo.add_self_eq_zero (B.b i d) + CharTwo.add_self_eq_zero (a d)

include B in
theorem passes [DecidableEq H] {k : ℤ} (hk : Odd k) : PassesMod H 2 k :=
  (B.system hk).some.realizes

end BinaryPairing
end CayleyGame
