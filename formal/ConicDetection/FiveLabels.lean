import ConicDetection.Six
import Mathlib.GroupTheory.Perm.Sign

/-!
# The two triples of permutations on three rows

Translations on Fin 3 are even, reflections are odd. Each pair of
distinct permutations of the same sign forces the entire column of
matched symbols to be constant.
-/

namespace ConicDetection.Three

open Equiv.Perm

abbrev S3 := Equiv.Perm (Fin 3)

@[simp]
theorem sign_left (i : Fin 3) : sign (wiring (.inl i)) = 1 := by
  fin_cases i <;> decide

@[simp]
theorem sign_right (i : Fin 3) : sign (wiring (.inr i)) = -1 := by
  fin_cases i <;> decide

/-- List the three permutations of sign opposite to the given one. -/
def opposite (σ : S3) (i : Fin 3) : S3 :=
  if sign σ = 1 then wiring (.inr i) else wiring (.inl i)

theorem opposite_sign (σ : S3) (i : Fin 3) : sign (opposite σ i) ≠ sign σ := by
  unfold opposite
  split
  next h => rw [h, sign_right]; decide
  next h => rw [sign_left]; exact Ne.symm h

theorem opposite_injective (σ : S3) : Function.Injective (opposite σ) := by
  intro i j he
  unfold opposite at he
  split at he
  · exact Sum.inr.inj (wiring_bijective.1 he)
  · exact Sum.inl.inj (wiring_bijective.1 he)

theorem opposite_exhaust {σ τ : S3} (h : sign τ ≠ sign σ) :
    ∃ i, opposite σ i = τ := by
  obtain ⟨a,rfl⟩ := wiring_bijective.2 τ
  cases a with
  | inl i =>
    rw [sign_left] at h
    exact ⟨i, if_neg h.symm⟩
  | inr i =>
    obtain ⟨b,rfl⟩ := wiring_bijective.2 σ
    cases b with
    | inl j => exact ⟨i, if_pos (sign_left j)⟩
    | inr j => exact (h ((sign_right i).trans (sign_right j).symm)).elim

/-- For a nonidentity translation of three letters every unordered
pair is an edge of its cycle. -/
private theorem adjacent {σ τ : S3} (hne : σ ≠ τ) (hs : sign σ = sign τ)
    (i j : Fin 3) (hij : i ≠ j) :
    ∃ k, (σ k = i ∧ τ k = j) ∨ (σ k = j ∧ τ k = i) := by
  obtain ⟨a,rfl⟩ := wiring_bijective.2 σ
  obtain ⟨b,rfl⟩ := wiring_bijective.2 τ
  have hab : a ≠ b := fun h => hne (congrArg wiring h)
  have key (g : Fin 3 → Index) (hg : g = Sum.inl ∨ g = Sum.inr) :
      ∀ a b : Fin 3, a ≠ b → ∀ i j : Fin 3, i ≠ j →
      ∃ k, (wiring (g a) k = i ∧ wiring (g b) k = j) ∨
        (wiring (g a) k = j ∧ wiring (g b) k = i) := by
    rcases hg with rfl | rfl <;> decide
  have hn : (1 : ℤˣ) ≠ -1 := by decide
  rcases a with a|a <;> rcases b with b|b
  · exact key Sum.inl (.inl rfl) a b (fun h => hab (congrArg Sum.inl h)) i j hij
  · rw [sign_left, sign_right] at hs
    exact (hn hs).elim
  · rw [sign_right, sign_left] at hs
    exact (hn hs.symm).elim
  · exact key Sum.inr (.inr rfl) a b (fun h => hab (congrArg Sum.inr h)) i j hij

theorem constant_of_same_sign {A : Type*} {f : Fin 3 → A} {σ τ : S3}
    (hne : σ ≠ τ) (hs : sign σ = sign τ) (h : ∀ k, f (σ k) = f (τ k))
    (i j : Fin 3) : f i = f j := by
  by_cases he : i = j
  · exact congrArg f he
  obtain ⟨k,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ := adjacent hne hs i j he
  · exact h k
  · exact (h k).symm

end ConicDetection.Three
