import CayleyGame.Beta

/-! # Polarization on elementary abelian subgroups -/

namespace CayleyGame

variable {G R : Type*} [Group G] [CommRing R]

def ArrayLaw.skew (a : ArrayLaw G R) (x y : G) := a.b x y - a.b y x

lemma ArrayLaw.square (a : ArrayLaw G R) {x : G} (hx : x ^ 2 = 1) (y : G) :
    a.b (x*y) (x*y) = a.b x x + a.b y y - a.b x y - a.b y x := by
  have h := a.law x y (x*y)
  have h' := a.law x x y
  rw [← mul_assoc, ← pow_two, hx, one_mul] at h
  rw [← pow_two, hx, a.left] at h'
  linear_combination h - h'

lemma BinaryLaw.distinct (b : BinaryLaw G) {x y : G}
    (hx : x ^ 2 = 1) (hy : y ^ 2 = 1) (hxy : (x*y)^2 = 1)
    (nx : x ≠ 1) (ny : y ≠ 1) (ne : x ≠ y) : b.skew x y = 1 := by
  have hn : x*y ≠ 1 := by
    intro h
    apply ne
    apply mul_left_cancel (a := x)
    rw [← pow_two, hx, h]
  have h := b.square hx y
  rw [b.diag _ hxy hn, b.diag _ hx nx, b.diag _ hy ny, CharTwo.add_self_eq_zero,
    sub_eq_add_neg, sub_eq_add_neg, CharTwo.neg_eq, CharTwo.neg_eq, zero_add] at h
  rw [ArrayLaw.skew, sub_eq_add_neg, CharTwo.neg_eq, ← h]

section Abelian

variable {A : Type*} [CommGroup A]

theorem ArrayLaw.skew_mul (b : ArrayLaw A R) (x y z : A) :
    b.skew (x*y) z = b.skew x z + b.skew y z := by
  have hy := b.law y z x
  rw [mul_comm y z, mul_comm y x] at hy
  have hz := b.law z y x
  rw [mul_comm z x] at hz
  unfold ArrayLaw.skew
  linear_combination b.law x y z + hy - hz

theorem ArrayLaw.double_skew (b : ArrayLaw A R) {x : A} (hx : x^2 = 1) (y : A) :
    b.skew x y + b.skew x y = 0 := by
  rw [← b.skew_mul, ← pow_two, hx, ArrayLaw.skew, b.left, b.right, sub_self]

lemma BinaryLaw.polar (b : BinaryLaw A) {x y : A}
    (hx : x ^ 2 = 1) (nx : x ≠ 1) (hy : y ^ 2 = 1) (ny : y ≠ 1) (ne : x ≠ y) :
    b.skew x y = 1 :=
  b.distinct hx hy (by rw [mul_pow, hx, hy, one_mul]) nx ny ne

end Abelian
end CayleyGame
