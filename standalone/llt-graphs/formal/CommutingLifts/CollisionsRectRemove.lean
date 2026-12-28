module
public import CommutingLifts.CollisionsRectElim

/-!
# Eliminating the last variable from a descending alternant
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


def powers (x : Fin n → R) (a : Fin n → ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => x j ^ (a i + deltaVec i)

variable (x : Fin (n+1) → R) (a : Fin (n+1) → ℕ)

def interval (i : Fin n) := Icc (a i.succ) (a i.castSucc)

def summand (i : Fin n) (j : Fin (n+1)) (k : ℕ) :=
  x (Fin.last n) ^ (a i.castSucc - k) * x j ^ (k + deltaVec i)

def reduced : Matrix (Fin (n+1)) (Fin (n+1)) R :=
  Matrix.of <| Fin.snoc (α := fun _ => Fin (n+1) → R)
    (fun i j => (x j - x (Fin.last n)) * ∑ k ∈ interval a i, summand x a i j k)
    (powers x a (Fin.last n))

theorem row_initial (i : Fin n) (j : Fin (n+1)) :
    reduced x a i.castSucc j = (x j - x (Fin.last n)) *
      ∑ k ∈ interval a i, summand x a i j k := by
  rw [reduced,Matrix.of_apply,Fin.snoc_castSucc]

theorem row_final (j : Fin (n+1)) : reduced x a (Fin.last n) j = x j ^ a (Fin.last n) := by
  simp [reduced,powers,deltaVec]

theorem eliminate (ha : Antitone a) : (powers x a).det = (reduced x a).det := by
  apply row_difference _ _ (fun i => x (Fin.last n) ^ (a i.castSucc - a i.succ + 1))
  · intro j
    rw [row_final]
    simp [powers,deltaVec]
  · intro i j
    rw [row_initial]
    have h1 : deltaVec i.castSucc = deltaVec i + 1 := by simp [deltaVec]; omega
    have h2 : deltaVec i.succ = deltaVec i := by simp [deltaVec]; omega
    simp only [powers,Matrix.of_apply,h1,h2,← Nat.add_assoc]
    exact (divided_power (x j) (x (Fin.last n)) (ha (Fin.castSucc_le_succ i))
      (deltaVec i)).symm

def compressed : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => ∑ k ∈ interval a i, summand x a i j.castSucc k

theorem remove (ha : Antitone a) :
    (powers x a).det =
      x (Fin.last n) ^ a (Fin.last n) *
      ((∏ i : Fin n, (x i.castSucc - x (Fin.last n))) * (compressed x a).det) := by
  rw [eliminate x a ha,last_column _ (fun i => by rw [row_initial,sub_self,zero_mul]),row_final]
  have he : (reduced x a).submatrix Fin.castSucc Fin.castSucc =
      Matrix.of fun i j => (x j.castSucc - x (Fin.last n)) * compressed x a i j :=
    Matrix.ext fun i j => row_initial x a i j.castSucc
  rw [he,Matrix.det_mul_row]

end Rect

end Collisions

end
end CommutingLifts
