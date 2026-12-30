module
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.Tactic.Ring

/-!
# The cubic norm, its multiplicative cancellation and the nilpotent linear factor
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace ThreeLane

open Finset
open scoped Classical

open Polynomial

namespace Step

variable {R S : Type*} [CommRing R] [CommRing S]
variable {z x : R} {D E : R[X]} {d e : ℕ}

def norm3 (z : R) (D : R[X]) :=
  D * D.comp (C z * X) * D.comp (C z ^ 2 * X)

/-- We record the degree as an index to make base change work even to zero rings. -/
def Normal (z : R) (D : R[X]) (d : ℕ) : Prop :=
  norm3 z D = (X ^ 3) ^ d

theorem norm3_mul (z : R) (D E : R[X]) :
    norm3 z (D * E) = norm3 z D * norm3 z E := by
  simp only [norm3, mul_comp]
  ring

theorem Normal.one (z : R) : Normal z 1 0 := by simp [Normal, norm3]

theorem Normal.mul (hd : Normal z D d) (he : Normal z E e) :
    Normal z (D * E) (d + e) := by
  unfold Normal at *
  rw [norm3_mul, hd, he, pow_add]

theorem Normal.map (f : R →+* S) (hd : Normal z D d) :
    Normal (f z) (D.map f) d := by
  simpa only [Normal, norm3, Polynomial.map_mul, map_comp, map_C, Polynomial.map_pow, map_X] using
    congrArg (Polynomial.map f) (show norm3 z D = _ from hd)

theorem Normal.dvd (hd : Normal z D d) : D ∣ (X ^ 3) ^ d := by
  rw [← show norm3 z D = _ from hd]
  exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _

theorem Normal.remove (hd : Normal z D d) (h : Normal z (D * E) (d + e)) :
    Normal z E e := by
  unfold Normal at *
  rw [norm3_mul, hd, pow_add] at h
  exact (((monic_X.pow 3).pow d).isRegular.left) h

theorem Normal.linear (hz : 1 + z + z^2 = 0) (hx : x^3 = 0) :
    Normal z (X - C x) 1 := by
  have hz' : 1 + C z + C z ^ 2 = 0 := by simpa using congrArg (C : R →+* R[X]) hz
  have hx' : C x ^ 3 = 0 := by simpa using congrArg (C : R →+* R[X]) hx
  simp only [Normal, norm3, sub_comp, X_comp, C_comp, pow_one]
  calc
    _ = X ^ 3 - C x ^ 3 + (1 + C z + C z ^ 2) *
        ((C z - 1) * X ^ 3 - C z * X ^ 2 * C x + X * C x ^ 2) := by ring
    _ = X ^ 3 := by rw [hz', hx', zero_mul, add_zero, sub_zero]

theorem Normal.X_pow (hz : 1 + z + z^2 = 0) (d : ℕ) :
    Normal z (X ^ d) d := by
  have hl : Normal z X 1 := by simpa using Normal.linear hz (x := 0) (by simp)
  induction d with
  | zero => simpa using Normal.one z
  | succ d ih => rw [pow_succ]; exact ih.mul hl

end Step

end ThreeLane

end
end CommutingLifts
