import QuinticTangents.Multiplier

/-! Exclusion of a line: the two homogeneous degree tests in
a chart chosen off the roots of f and g. -/

namespace QuinticTangents
open Polynomial

variable {K : Type*} [Field K]
variable {f g E F G : K[X]}

theorem no_low_relation {n : ℕ} (cp : IsCoprime f g)
    (e : E.natDegree < n*g.natDegree) (t : F.natDegree < n*f.natDegree)
    (eq : f^n * E + g^n * F = 0) : E = 0 ∧ F = 0 := by
  have d : g^n ∣ E := (cp.symm.pow (m := n) (n := n)).dvd_of_dvd_mul_left
    ⟨-F, by linear_combination eq⟩
  have b : f^n ∣ F := (cp.pow (m := n) (n := n)).dvd_of_dvd_mul_left
    ⟨-E, by linear_combination eq⟩
  constructor
  · by_contra he
    have h := natDegree_le_of_dvd d he
    rw [natDegree_pow] at h
    exact (not_le.mpr e) h
  · by_contra hf
    have h := natDegree_le_of_dvd b hf
    rw [natDegree_pow] at h
    exact (not_le.mpr t) h

/-- Both mixed coefficients vanish. E and F include all terms absorbed
by the two fourth powers, with signs moved to the left. -/
theorem mixed_line {A B : K} (cp : IsCoprime f g)
    (ef : E.natDegree < 2*g.natDegree) (tf : F.natDegree < 2*f.natDegree)
    (hG : G ≠ 0) (hf : f ≠ 0) (hg : g ≠ 0)
    (eq : f^4 * E + g^4 * F = f^2 * g^2 * G * (f*C A + g*C B)) :
    A = 0 ∧ B = 0 := by
  have d : g^2 ∣ E := (cp.symm.pow (m := 2) (n := 4)).dvd_of_dvd_mul_left
    ⟨f^2 * G * (f*C A + g*C B) - g^2*F, by linear_combination eq⟩
  have b : f^2 ∣ F := (cp.pow (m := 2) (n := 4)).dvd_of_dvd_mul_left
    ⟨g^2 * G * (f*C A + g*C B) - f^2*E, by linear_combination eq⟩
  have he : E = 0 := by
    by_contra e
    have h := natDegree_le_of_dvd d e
    rw [natDegree_pow] at h
    exact (not_le.mpr ef) h
  have hF : F = 0 := by
    by_contra t
    have h := natDegree_le_of_dvd b t
    rw [natDegree_pow] at h
    exact (not_le.mpr tf) h
  rw [he, hF, mul_zero, mul_zero, add_zero] at eq
  have h := (mul_eq_zero.mp eq.symm).resolve_left
    (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hf) (pow_ne_zero 2 hg)) hG)
  have r := no_low_relation (n := 1) (E := C A) (F := C B) cp
    (by rw [natDegree_C]; omega) (by rw [natDegree_C]; omega) (by simpa using h)
  simpa using r

end QuinticTangents
