module
public import CommutingLifts.SpringerCutsSelectors

/-!
# Suffix projections, with independent control of the two endpoint tests
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace SpringerCuts

open Finset
open scoped Classical

namespace Shear
open Matrix
variable {n : ℕ} {K : Type*} [CommRing K]

def suffix (K : Type*) [Zero K] [One K] (a k : Fin n) : K :=
  if a ≤ k then 1 else 0

def attach (x : Matrix (Fin n) (Fin n) K × Option (Fin n)) : Node (Fin n) K :=
  (x.1, match x.2 with
    | none => fun _ => 1
    | some a => suffix K a)

abbrev Masked (n : ℕ) (K : Type*) := Matrix (Fin n) (Fin n) K × Option (Fin n)

def marks (l : List (Masked n K)) : List (Fin n) := l.filterMap Prod.snd

lemma change (i j a : Fin n) (h : j.val = i.val + 1) (ne : a ≠ j) :
    suffix K a i = suffix K a j := by
  have e : a ≤ i ↔ a ≤ j := by omega
  simp [suffix, e]

theorem misses (i j : Fin n) (h : j.val = i.val + 1) (l : List (Masked n K))
    (off : j ∉ marks l) : hits i j (l.map attach) = 0 := by
  induction l with
  | nil => rfl
  | cons x t ih =>
    rcases x with ⟨X, _ | a⟩
    · simp only [marks, List.filterMap_cons] at off
      simpa [attach, hits] using ih off
    · simp [marks] at off
      have ne : a ≠ j := Ne.symm off.1
      have ht : j ∉ marks t := by simpa [marks] using off.2
      simpa [attach, hits, change i j a h ne] using ih ht

theorem unique (i j : Fin n) (h : j.val = i.val + 1) (l : List (Masked n K))
    (ok : (marks l).Nodup) : hits i j (l.map attach) ≤ 1 := by
  induction l with
  | nil => exact le_of_eq rfl |>.trans (Nat.zero_le _)
  | cons x t ih =>
    rcases x with ⟨X, _ | a⟩
    · simp only [marks, List.filterMap_cons] at ok
      simpa [attach, hits] using ih ok
    · change (a :: marks t).Nodup at ok
      obtain ⟨fresh, rest⟩ := List.nodup_cons.mp ok
      by_cases e : a = j
      · subst a
        simp only [List.map_cons, attach, hits, misses i j h t fresh]
        split <;> omega
      · simpa [attach, hits, change i j a h e] using ih rest

theorem marked_bound (i j a b : Fin n) (h : j.val = i.val + 1)
    (ha : i ≠ a) (hb : j ≠ b) (A : Matrix (Fin n) (Fin n) K)
    (l : List (Masked n K)) (ok : (marks l).Nodup) :
    ∃ c d : K, ∀ z : K, chain (plus i j z) (minus i j z) A (l.map attach) a b = c + z * d :=
  internal_bound i j a b (by omega) ha hb A _ (unique i j h l ok)

theorem no_mark (i j a b : Fin n) (h : j.val = i.val + 1)
    (A : Matrix (Fin n) (Fin n) K) (l : List (Masked n K)) (off : j ∉ marks l) :
    let M := inner i j 0 A (l.map attach)
    ∀ z : K, chain (plus i j z) (minus i j z) A (l.map attach) a b =
      M a b + (if i = a then z * M j b else 0) -
        (if j = b then (M a i + (if i = a then z * M j i else 0)) * z else 0) := by
  intro M z
  rw [move i j (by omega), unchanged i j A _ (misses i j h l off) z]
  exact entry i j a b z M

end Shear

end SpringerCuts

end
end CommutingLifts
