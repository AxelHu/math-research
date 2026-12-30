module
public import CommutingLifts.SpringerCutsShear

/-!
# Moving the simple shear to the retained selectors in a path relation
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace SpringerCuts

open Finset
open scoped Classical

namespace Shear
open Matrix

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [CommRing K]

abbrev Node (ι K : Type*) := Matrix ι ι K × (ι → K)

def chain (U W A : Matrix ι ι K) : List (Node ι K) → Matrix ι ι K
  | [] => U * A * W
  | (X, s) :: t => U * X * W * diagonal s * chain U W A t

def inner (i j : ι) (z : K) (A : Matrix ι ι K) : List (Node ι K) → Matrix ι ι K
  | [] => A
  | (X, s) :: t =>
    X * (diagonal s + z • single i j (s i - s j)) * inner i j z A t

theorem move (i j : ι) (h : i ≠ j) (z : K) (A : Matrix ι ι K)
    (l : List (Node ι K)) :
    chain (plus i j z) (minus i j z) A l =
      plus i j z * inner i j z A l * minus i j z := by
  induction l with
  | nil => rfl
  | cons x t ih =>
    rcases x with ⟨X, s⟩
    simp only [chain, inner, ih, ← selector _ _ h, Matrix.mul_assoc]

def hits (i j : ι) : List (Node ι K) → ℕ
  | [] => 0
  | (_, s) :: t => (if s i = s j then 0 else 1) + hits i j t

theorem unchanged (i j : ι) (A : Matrix ι ι K) (l : List (Node ι K))
    (h : hits i j l = 0) (z : K) : inner i j z A l = inner i j 0 A l := by
  induction l with
  | nil => rfl
  | cons x t ih =>
    rcases x with ⟨X, s⟩
    simp only [hits] at h
    by_cases e : s i = s j
    · simp only [e, ↓reduceIte, zero_add] at h
      simp [inner, e, ih h]
    · simp [e] at h

theorem one_change (i j : ι) (A : Matrix ι ι K) (l : List (Node ι K))
    (h : hits i j l ≤ 1) :
    ∃ B : Matrix ι ι K, ∀ z : K, inner i j z A l = inner i j 0 A l + z • B := by
  induction l with
  | nil => exact ⟨0, by simp [inner]⟩
  | cons x t ih =>
    rcases x with ⟨X, s⟩
    simp only [hits] at h
    by_cases e : s i = s j
    · simp only [e, ↓reduceIte, zero_add] at h
      obtain ⟨B, hB⟩ := ih h
      refine ⟨X * diagonal s * B, fun z => ?_⟩
      rw [inner, inner, hB z]
      simp [e, Matrix.mul_add]
    · simp only [e, ↓reduceIte] at h
      have ht : hits i j t = 0 := by omega
      refine ⟨X * single i j (s i - s j) * inner i j 0 A t, fun z => ?_⟩
      rw [inner, inner, unchanged i j A t ht z]
      rw [zero_smul, add_zero, Matrix.mul_add, Matrix.mul_smul, Matrix.add_mul,
        Matrix.smul_mul]

theorem internal_bound (i j a b : ι) (ne : i ≠ j) (ha : i ≠ a) (hb : j ≠ b)
    (A : Matrix ι ι K) (l : List (Node ι K)) (h : hits i j l ≤ 1) :
    ∃ c d : K, ∀ z : K, chain (plus i j z) (minus i j z) A l a b = c + z * d := by
  obtain ⟨B, hB⟩ := one_change i j A l h
  refine ⟨inner i j 0 A l a b, B a b, fun z => ?_⟩
  rw [move i j ne, pad_right _ _ _ _ ha hb, hB]
  rfl

end Shear

end SpringerCuts

end
end CommutingLifts
