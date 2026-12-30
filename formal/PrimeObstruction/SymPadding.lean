import PrimeObstruction.SymDeletion
import CayleyGame.Transfer

/-!
# Returning to alternating lists

Deletion on the signed side removes a letter of either sign.
On the padded side it removes two consecutive copies of the
distinguished question. They can be inserted back independently.
-/

noncomputable section
namespace PrimeObstruction.Symmetric

open CayleyGame (Erases pad pad_map pad_cancels pad_evaluation alternating delta Cancels)
open Sum

variable {X Y : Type*} [DecidableEq Y]

lemma delete_mk (y : Y) (l : List (Y × Bool)) :
    delete y (FreeGroup.mk l) = FreeGroup.mk (l.filter (fun z => z.1 != y)) := by
  have he : FreeGroup.lift (FreeGroup.of (α := Y)) = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    intro a
    rw [FreeGroup.lift_apply_of, MonoidHom.id_apply]
  conv_rhs => rw [← MonoidHom.id_apply _ (FreeGroup.mk _), ← he]
  rw [delete, FreeGroup.lift_mk, FreeGroup.lift_mk]
  induction l with
  | nil => rfl
  | cons z l ih =>
    obtain ⟨a, t⟩ := z
    by_cases h : a = y <;> cases t <;> simp [h, ih]

lemma insert_deleted (y : Y) (l : List (Y × Bool)) (p : List Y)
    (h : Erases Eq (p ++ pad y (l.filter (fun z => z.1 != y)))) :
    Erases Eq (p ++ pad y l) := by
  induction l generalizing p with
  | nil => exact h
  | cons z l ih =>
    obtain ⟨a, t⟩ := z
    by_cases ha : a = y
    · subst a
      have hv := ih p (by simpa using h)
      cases t <;> simpa [pad] using Erases.insert p (pad y l) (rfl : y = y) hv
    let q := if t then [a, y] else [y, a]
    have he : pad y ((a, t) :: l) = q ++ pad y l := by cases t <;> rfl
    rw [he, ← List.append_assoc]
    apply ih
    rw [List.append_assoc]
    simpa [ha, pad, q] using h

theorem based_padding {b : X} {l : List ((X ⊕ Y) × Bool)} (h : Based b (FreeGroup.mk l)) :
    Cancels player (pad (inl b) l) := by
  intro σ
  have he := h σ
  rw [FreeGroup.map.mk, delete_mk] at he
  rw [pad_map]
  exact insert_deleted (σ b) _ [] (pad_cancels _ he)

variable [DecidableEq X]

lemma pad_count (b x : X) (hx : x ≠ b) (l : List ((X ⊕ Y) × Bool)) :
    alternating (delta (inl x)) (pad (inl b) l) =
      Multiplicative.toAdd (count x (FreeGroup.mk l)) := by
  have he : delta (inl (β := Y) x) (inl b) = 0 := by simp [delta, hx.symm]
  rw [pad_evaluation]
  simp only [he, sub_zero, count]

end PrimeObstruction.Symmetric
