import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Signed lifts and changes of coordinates in a two dimensional space. -/
noncomputable section
open Set Filter Matrix
open scoped Classical
namespace CutOverlaps.PlaceSelect

abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ
abbrev Vec := Fin 2 → ℂ
abbrev Place := AbsoluteValue ℂ ℝ
abbrev words (D : Finset Mat) := Submonoid.closure (↑D : Set Mat)
abbrev positive (D : Finset Mat) := Subsemigroup.closure (↑D : Set Mat)

def Signed (X : Mat) : Prop := X.det = 1 ∨ X.det = -1

def Same (X Y : Mat) : Prop := X = Y ∨ X = -Y

def Short (D : Finset Mat) (n : ℕ) (X : Mat) : Prop :=
  ∃ l : List Mat, (∀ M ∈ l, M ∈ D) ∧ l.length ≤ n ∧ l.prod = X

def DensePair (D : Finset Mat) : Prop :=
  ∃ A ∈ words D, ∃ B ∈ words D, ∃ P : Mat, P.det ≠ 0 ∧
    ∃ a b : ℂ, ‖b‖ < ‖a‖ ∧ P⁻¹ * A * P = !![a,0;0,b] ∧
      ∀ i j, (P⁻¹ * B * P) i j ≠ 0

def Independent (X Y : Mat) : Prop :=
  ∀ z : Vec, z ≠ 0 → ∀ α β : ℂ, X.mulVec z = α • z → Y.mulVec z = β • z → False

variable {D : Finset Mat} {X Y A B : Mat} {v : Place} {n : ℕ}

theorem Signed.ne (h : Signed X) : X.det ≠ 0 := by
  rcases h with h|h <;> rw [h] <;> simp

theorem Signed.one : Signed 1 := Or.inl det_one

theorem Signed.mul (x : Signed X) (y : Signed Y) : Signed (X * Y) := by
  unfold Signed
  rw [det_mul]
  rcases x with x|x <;> rcases y with y|y <;> simp [x,y]

theorem Signed.inv (x : Signed X) : Signed X⁻¹ := by
  unfold Signed
  rw [det_nonsing_inv, Ring.inverse_eq_inv]
  rcases x with x|x <;> simp [x]

theorem Signed.abs (v : Place) (x : Signed X) : v X.det = 1 := by
  rcases x with x|x <;> rw [x] <;> simp

theorem Signed.word (h : ∀ Y ∈ D, Signed Y) (hx : X ∈ words D) : Signed X := by
  induction hx using Submonoid.closure_induction with
  | mem x hx => exact h x hx
  | one => exact Signed.one
  | mul _ _ _ _ h k => exact h.mul k

theorem Short.word (h : Short D n X) : X ∈ words D := by
  obtain ⟨l,hl,_,rfl⟩ := h
  exact (words D).list_prod_mem fun x hx => Submonoid.subset_closure (hl x hx)

theorem pos_word (h : X ∈ positive D) : X ∈ words D :=
  Subsemigroup.closure_le (S := (words D).toSubsemigroup) |>.mpr
    (fun _ hx => Submonoid.subset_closure hx) h

theorem word_cases (h : X ∈ words D) : X = 1 ∨ X ∈ positive D := by
  induction h using Submonoid.closure_induction with
  | mem x hx => exact .inr (Subsemigroup.subset_closure hx)
  | one => exact .inl rfl
  | mul _ _ _ _ h k =>
    rcases h with rfl|h
    · simpa using k
    rcases k with rfl|k
    · exact .inr (by simpa using h)
    exact .inr (mul_mem h k)

theorem adj (h : X.det ≠ 0) : X⁻¹ * X = 1 :=
  nonsing_inv_mul X (isUnit_iff_ne_zero.mpr h)

theorem coadj (h : X.det ≠ 0) : X * X⁻¹ = 1 :=
  mul_nonsing_inv X (isUnit_iff_ne_zero.mpr h)

theorem adj_assoc (h : X.det ≠ 0) (Y : Mat) : X⁻¹ * (X * Y) = Y := by
  rw [← mul_assoc, adj h, one_mul]

theorem coadj_assoc (h : X.det ≠ 0) (Y : Mat) : X * (X⁻¹ * Y) = Y := by
  rw [← mul_assoc, coadj h, one_mul]

theorem adj_adj (h : X.det ≠ 0) : (X⁻¹)⁻¹ = X :=
  nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr h)

theorem adj_ne (h : X.det ≠ 0) : X⁻¹.det ≠ 0 := by
  rw [det_nonsing_inv, Ring.inverse_eq_inv]
  exact inv_ne_zero h

theorem nonsing (h : X.det ≠ 0) (k : Y.det ≠ 0) : (X * Y).det ≠ 0 := by
  rw [det_mul]
  exact mul_ne_zero h k

theorem mul_entry (X Y : Mat) (i j : Fin 2) :
    (X * Y) i j = X i 0 * Y 0 j + X i 1 * Y 1 j := by
  rw [mul_apply, Fin.sum_univ_two]

theorem Same.left (h : Same X Y) (P : Mat) : Same (P * X) (P * Y) := by
  rcases h with h|h <;> simp [Same, h]

theorem Same.right (h : Same X Y) (P : Mat) : Same (X * P) (Y * P) := by
  rcases h with h|h <;> simp [Same, h]

theorem Same.cancel (h : Same (X * A) (X * B)) (hx : X.det ≠ 0) : Same A B := by
  simpa only [adj_assoc hx] using h.left X⁻¹

end CutOverlaps.PlaceSelect
