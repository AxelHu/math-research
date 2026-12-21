import CayleyGame.Words

/-!
# From signed free-group words to ordinary cancelling lists

A positive letter x becomes x b, and a negative letter x becomes
b x. A free reduction of one inverse pair gives two adjacent deletions
after padding. The proof uses the actual free-group reduction relation.
-/

namespace CayleyGame

variable {X Q : Type*}

def pad (b : X) (l : List (X × Bool)) : List X :=
  l.flatMap fun z => if z.2 then [z.1, b] else [b, z.1]

lemma pad_map (L : X → Q) (b : X) (l : List (X × Bool)) :
    (pad b l).map L = pad (L b) (l.map fun z => (L z.1, z.2)) := by
  induction l with
  | nil => rfl
  | cons z l ih =>
    obtain ⟨x, t⟩ := z
    cases t <;> simp [pad] at ih ⊢ <;> exact ih

private lemma insert_two {p s : List X} (x y : X) (h : Erases Eq (p ++ s)) :
    Erases Eq (p ++ x :: y :: y :: x :: s) := by
  have hx : Erases Eq (p ++ x :: x :: s) := .insert p s rfl h
  have he : Erases Eq ((p ++ [x]) ++ x :: s) := by simpa using hx
  simpa using Erases.insert (p ++ [x]) (x :: s) (rfl : y = y) he

private lemma pad_step (b : X) {u v : List (X × Bool)} (h : FreeGroup.Red.Step u v)
    (hv : Erases Eq (pad b v)) : Erases Eq (pad b u) := by
  obtain @⟨p, s, x, t⟩ := h
  cases t <;> simp [pad] at hv ⊢ <;> exact insert_two _ _ hv

theorem pad_cancels (b : X) {u : List (X × Bool)} (h : FreeGroup.mk u = 1) :
    Erases Eq (pad b u) := by
  rw [FreeGroup.one_eq_mk] at h
  obtain ⟨l, hr, hl⟩ := FreeGroup.Red.exact.mp h
  obtain rfl := FreeGroup.Red.nil_iff.mp hl
  clear h
  induction hr using Relation.ReflTransGen.head_induction_on with
  | refl => exact .nil
  | head h _ ih => exact pad_step b h ih

lemma pad_evaluation (b : X) (f : X → ℤ) (l : List (X × Bool)) :
    alternating f (pad b l) =
      Multiplicative.toAdd (FreeGroup.lift (fun x => Multiplicative.ofAdd (f x - f b))
        (FreeGroup.mk l)) := by
  rw [FreeGroup.lift_mk]
  induction l with
  | nil => rfl
  | cons z l ih =>
    obtain ⟨x, t⟩ := z
    cases t <;> simp [pad, alternating] at ih ⊢ <;> rw [ih] <;> ring

end CayleyGame
