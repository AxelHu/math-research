import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Data.List.Nodup

/-!
# Ordered cancellation with cross-player commutation

The proof works for any monoid. Local operators need only be involutions,
and actions of distinct players commute. No relation is imposed between
different questions of one player.
-/

namespace KleinCorrelations

variable {Q J X M : Type*}

/-- Built from the empty list by inserting adjacent equal pairs. -/
inductive Erases : List Q → Prop
  | nil : Erases []
  | insert (a b : List Q) (s : Q) : Erases (a ++ b) → Erases (a ++ s :: s :: b)

variable [Monoid M]

lemma Erases.prod {w : List Q} (h : Erases w) (T : Q → M) (hT : ∀ s, T s * T s = 1) :
    (w.map T).prod = 1 := by
  induction h with
  | nil => simp
  | insert a b s _ ih =>
    simp only [List.map_append, List.prod_append] at ih
    simp only [List.map_append, List.prod_append, List.map_cons, List.prod_cons]
    rwa [← mul_assoc (T s), hT, one_mul]

def joint (L : J → X → Q) (A : J → Q → M) (order : List J) (x : X) : M :=
  (order.map fun j => A j (L j x)).prod

private lemma split_prod (f g : X → M) (h : ∀ x y, Commute (g x) (f y)) (w : List X) :
    (w.map (fun x => f x * g x)).prod = (w.map f).prod * (w.map g).prod := by
  induction w with
  | nil => simp
  | cons x w ih =>
    simp only [List.map_cons, List.prod_cons, ih]
    have hc : Commute (g x) (w.map f).prod := by
      apply Commute.list_prod_right
      intro v hv
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp hv
      exact h x y
    rw [mul_assoc, ← mul_assoc (g x), hc.eq, mul_assoc, mul_assoc]

theorem word_identity (L : J → X → Q) (A : J → Q → M)
    (invol : ∀ j s, A j s * A j s = 1)
    (cross : ∀ i j, i ≠ j → ∀ s t, Commute (A i s) (A j t))
    (order : List J) (ho : order.Nodup)
    (w : List X) (hw : ∀ j, Erases (w.map (L j))) :
    (w.map (joint L A order)).prod = 1 := by
  induction order with
  | nil =>
    clear hw ho
    induction w with
    | nil => rfl
    | cons x w ih => rw [List.map_cons, List.prod_cons, ih, mul_one]; rfl
  | cons i js ih =>
    obtain ⟨hi, hj⟩ := List.nodup_cons.mp ho
    let f := fun x => A i (L i x)
    have hc : ∀ x y, Commute (joint L A js x) (f y) := by
      intro x y
      apply Commute.list_prod_left
      intro v hv
      obtain ⟨j, h, rfl⟩ := List.mem_map.mp hv
      exact cross j i (fun hji => hi (hji ▸ h)) _ _
    have hf : (w.map f).prod = 1 := by
      simpa only [List.map_map, Function.comp_def] using (hw i).prod (A i) (invol i)
    have he : joint L A (i :: js) = fun x => f x * joint L A js x := by
      funext x
      simp only [joint, List.map_cons, List.prod_cons, f]
    rw [he, split_prod _ _ hc, hf, ih hj, one_mul]

end KleinCorrelations
