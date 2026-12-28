module
public import CommutingLifts.CollisionsRectJoin

/-!
# Recovering the two partition profiles by ordinary alternant duality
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


def front (b r : ℕ) (z : Fin (b+r) → ℕ) (i : Fin b) := r + z (Fin.castAdd r i)
def tail (b r : ℕ) (z : Fin (b+r) → ℕ) := z ∘ Fin.natAdd b

theorem glue_shifts (z : Fin (b+r) → ℕ) :
    shifted z = glue (shifted (front b r z)) (shifted (tail b r z)) := by
  apply Finsupp.ext
  intro k
  refine Fin.addCases (fun i => ?_) (fun i => ?_) k
  · rw [glue_front]
    simp only [shifted,exponent,front,delta_head]
    omega
  · rw [glue_back]
    simp only [shifted,exponent,tail,Function.comp_apply,delta_tail]

theorem front_mono {z : Fin (b+r) → ℕ} (hz : Antitone z) : Antitone (front b r z) :=
  fun _ _ h => Nat.add_le_add_left (hz h) _

theorem tail_mono {z : Fin (b+r) → ℕ} (hz : Antitone z) : Antitone (tail b r z) :=
  fun _ _ h => hz (Nat.add_le_add_left h b)

theorem joint_minor {z : Fin (b+r) → ℕ} (hz : Antitone z)
    {p : Fin b → ℕ} {q : Fin r → ℕ} (hp : Antitone p) (hq : Antitone q) :
    (joint (minor R p) (minor R q)).coeff (shifted z) =
      if p = front b r z ∧ q = tail b r z then 1 else 0 := by
  rw [glue_shifts z,joint_coeff,dual (front_mono hz) hp,dual (tail_mono hz) hq]
  split_ifs <;> simp_all

def increased (k : ℕ) (p : Fin n → ℕ) := fun i => k + p i

theorem in_variables {U : Type*} (f : Fin n → U) (p : Fin n → ℕ) :
    rename f (minor ℤ p) = (powers (X ∘ f) p).det := by
  rw [← generic,AlgHom.map_det]
  apply congrArg Matrix.det
  apply Matrix.ext
  intro i j
  change rename f (X (R := ℤ) j ^ _) = X (f j) ^ _
  rw [map_pow,rename_X]

theorem extra (x : Fin n → R) (k : ℕ) (p : Fin n → ℕ) :
    (∏ i, x i ^ k) * (powers x p).det = (powers x (increased k p)).det := by
  rw [← Matrix.det_mul_row (fun i => x i ^ k)]
  apply congrArg Matrix.det
  apply Matrix.ext
  intro i j
  simp [powers,increased,pow_add,mul_assoc]

theorem column (x : Fin (b+r) → R) (k : ℕ) (p : Fin b → ℕ) (q : Fin r → ℕ) :
    (((∏ i : Fin b, x (Fin.castAdd r i) ^ k) * (powers (x ∘ Fin.castAdd r) 0).det) *
      (powers (x ∘ Fin.natAdd b) 0).det) *
      (value (x ∘ Fin.castAdd r) p * value (x ∘ Fin.natAdd b) q) =
    (powers (x ∘ Fin.castAdd r) (increased k p)).det * (powers (x ∘ Fin.natAdd b) q).det := by
  rw [← extra,← multiply_value _ p,← multiply_value _ q]
  simp only [Function.comp_apply]
  ac_rfl

end Rect

end Collisions

end
end CommutingLifts
