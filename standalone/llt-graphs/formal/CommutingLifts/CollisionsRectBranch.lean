module
public import CommutingLifts.CollisionsRectExpand

/-!
# Schur branching in the integral bialternant convention, valid on any alphabet
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Collisions

open Cumulants Cumulants.Alternant
open Finset Equiv Matrix MvPolynomial
open scoped Classical

namespace Rect

variable {n b c d r : ℕ} {R : Type*} [CommRing R]


def substZ {U : Type*} (x : U → R) := aeval (R := ℤ) x

def value (x : Fin n → R) (a : Fin n → ℕ) : R := aeval x (schurPoly ℤ a)

theorem int_eval {U : Type*} (P : MvPolynomial U ℤ) :
    substZ X P = P := by
  unfold substZ
  induction P using MvPolynomial.induction_on with
  | C z => rw [aeval_C]
           exact RingHom.congr_fun (Subsingleton.elim (algebraMap ℤ (MvPolynomial U ℤ)) MvPolynomial.C) z
  | add p q hp hq => rw [map_add,hp,hq]
  | mul_X p i hp => rw [map_mul,hp,aeval_X]

theorem universal (a : Fin n → ℕ) : value X a = schurPoly ℤ a := by
  exact int_eval _

theorem rename_value {U : Type*} (i : Fin n → U) (a : Fin n → ℕ) :
    value (X ∘ i) a = rename i (schurPoly ℤ a) := by
  rw [value,← aeval_rename]
  exact int_eval _

theorem symmetric_value (x : Fin n → R) (a : Fin n → ℕ) (e : Perm (Fin n)) :
    value (x ∘ e) a = value x a := by
  rw [value,value,← aeval_rename,schur_symmetric a e]

theorem generic (a : Fin n → ℕ) :
    (powers (X (R := R)) a).det = minor R a := by
  rw [minor,alternant]
  apply congrArg Matrix.det
  apply Matrix.ext
  intro i j
  simp [powers,shifted]

theorem empty_power : (powers (X (R := R)) (0 : Fin n → ℕ)).det = vandermonde R n := by
  rw [generic,minor,Alternant.vandermonde]
  apply congrArg
  funext i
  simp [shifted]

theorem multiply_value (x : Fin n → R) (a : Fin n → ℕ) :
    (powers x 0).det * value x a = (powers x a).det := by
  have hm (v : Fin n → ℕ) : aeval x (powers (X (R := ℤ)) v).det = (powers x v).det := by
    rw [AlgHom.map_det]
    apply congrArg Matrix.det
    apply Matrix.ext
    intro i j
    change aeval x ((X j) ^ _) = x j ^ _
    rw [map_pow,aeval_X]
  rw [← hm 0,← hm a,value,← map_mul,empty_power,generic,delta_schur]

theorem value_zero (x : Fin n → R) : value x 0 = 1 := by
  have he : schurPoly ℤ (0 : Fin n → ℕ) = 1 := by
    apply mul_left_cancel₀ (delta_ne n)
    rw [delta_schur,mul_one,← generic,empty_power]
  rw [value,he,map_one]

theorem schur_branch {a : Fin (n+1) → ℕ} (ha : Antitone a) :
    schurPoly ℤ a = ∑ v ∈ interlaces a,
      rename Fin.castSucc (schurPoly ℤ v) * X (Fin.last n) ^ (mass a - mass v) := by
  let x : Fin (n+1) → MvPolynomial (Fin (n+1)) ℤ := X
  have hn : (powers x 0).det ≠ 0 := by rw [empty_power]; exact delta_ne _
  apply mul_left_cancel₀ hn
  rw [← universal,multiply_value,power_branch x a ha,zero_branch]
  rw [mul_assoc]
  apply congrArg
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro v _
  rw [← rename_value,← mul_assoc,multiply_value]

theorem branch (x : Fin (n+1) → R) {a : Fin (n+1) → ℕ} (ha : Antitone a) :
    value x a = ∑ v ∈ interlaces a,
      value (x ∘ Fin.castSucc) v * x (Fin.last n) ^ (mass a - mass v) := by
  rw [value,schur_branch ha,map_sum]
  exact sum_congr rfl fun _ _ => by rw [map_mul,aeval_rename,map_pow,aeval_X]; rfl

end Rect

end Collisions

end
end CommutingLifts
