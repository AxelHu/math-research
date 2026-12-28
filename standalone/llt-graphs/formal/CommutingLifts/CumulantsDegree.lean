module
public import CommutingLifts.CumulantsGenerators
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Homogeneous parts with arbitrary generator shifts
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Degree
open Finset MvPolynomial
open scoped Classical

variable {V W K I : Type*} [CommRing K]

/-- Project to total degree n in a copy whose basis has degree a.
This is zero (not the constant piece) for n < a. -/
def slice (a n : ℕ) : MvPolynomial V K →ₗ[K] MvPolynomial V K :=
  if a ≤ n then homogeneousComponent (n-a) else 0

theorem at_zero (n : ℕ) : slice (K := K) (V := V) 0 n = homogeneousComponent n := by
  simp [slice]

theorem project {r : MvPolynomial V K} {d : ℕ} (h : r.IsHomogeneous d) (a n : ℕ) :
    slice a n r = if n = a+d then r else 0 := by
  rw [slice]
  split
  · rw [homogeneousComponent_of_mem h]
    split_ifs <;> first | rfl | omega
  · rw [LinearMap.zero_apply, ite_eq_right (by omega)]

theorem twice (a n : ℕ) (r : MvPolynomial V K) :
    slice a n (slice a n r) = slice a n r := by
  rw [slice]
  split
  · exact homogeneousComponent_eq_self (homogeneousComponent_isHomogeneous _ _)
  · simp

theorem times {r : MvPolynomial V K} {d : ℕ} (h : r.IsHomogeneous d)
    (a n : ℕ) (f : MvPolynomial V K) :
    slice a n (r*f) = r * slice (a+d) n f := by
  induction f using MvPolynomial.induction_on' with
  | monomial m x =>
    have hm := isHomogeneous_monomial x (show m.degree = m.degree from rfl)
    rw [project (h.mul hm),project hm,add_assoc]
    split <;> simp
  | add p q hp hq => rw [mul_add,map_add,hp,hq,map_add,mul_add]

theorem homogeneous {n : ℕ} {r : MvPolynomial V K} (h : slice 0 n r = r) :
    r.IsHomogeneous n := by
  rw [← h,at_zero]
  exact homogeneousComponent_isHomogeneous _ _

theorem rename (p : V → W) (f : MvPolynomial V K) (n : ℕ) :
    aeval (fun i => X (p i) : V → MvPolynomial W K) (homogeneousComponent n f) =
      homogeneousComponent n (aeval (fun i => X (p i)) f) := by
  have he : aeval (fun i => X (p i) : V → MvPolynomial W K) =
      MvPolynomial.rename p := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [aeval_X,rename_X]
  rw [he,rename_homogeneousComponent]

theorem specialize (p : V → MvPolynomial W K) (hp : ∀ i, (p i).IsHomogeneous 1)
    (r : MvPolynomial V K) (a n : ℕ) :
    aeval p (slice a n r) = slice a n (aeval p r) := by
  induction r using MvPolynomial.induction_on' with
  | monomial m x =>
    have hm := isHomogeneous_monomial x (show m.degree = m.degree from rfl)
    have hq := hm.aeval p hp
    rw [one_mul] at hq
    rw [project hm,project hq]
    split <;> simp
  | add r s hr hs => rw [map_add,map_add,hr,hs,map_add,map_add]

theorem move {r : MvPolynomial V K} {a b : ℕ} (h : slice a b r = r)
    (n : ℕ) (x : MvPolynomial V K) : slice a n (r*x) = r * slice b n x := by
  by_cases hab : a ≤ b
  · have hr : r.IsHomogeneous (b-a) := by
      rw [← h, slice, ite_eq_left hab]
      exact homogeneousComponent_isHomogeneous _ _
    rw [times hr, Nat.add_sub_of_le hab]
  · rw [slice,ite_eq_right hab, LinearMap.zero_apply] at h
    rw [← h,zero_mul,map_zero,zero_mul]

end Degree

end Cumulants

end
end CommutingLifts
