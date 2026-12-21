import CayleyGame.Words
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Noncrossing reflections in an alternating list of pairs -/

namespace CayleyGame

variable {X : Type*} {R : X → X → Prop}

lemma Erases.append {v w : List X} (hv : Erases R v) (hw : Erases R w) :
    Erases R (v ++ w) := by
  induction hv with
  | nil => exact hw
  | insert p s h _ ih =>
    rw [List.append_assoc] at ih
    rw [List.append_assoc, List.cons_append, List.cons_append]
    exact .insert _ _ h ih

lemma Erases.wrap {v : List X} (hv : Erases R v) {x y : X} (h : R x y) :
    Erases R (x :: (v ++ [y])) := by
  induction hv with
  | nil => exact .insert [] [] h .nil
  | @insert p s a b he _ ih =>
    rw [List.append_assoc] at ih
    rw [List.append_assoc, List.cons_append, List.cons_append]
    exact .insert (x :: p) (s ++ [y]) he ih

/-- One consecutive interval of pair indices. -/
def pairs (E O : ℕ → X) (s n : ℕ) :=
  (List.range' s n).flatMap (fun i => [E i, O i])

lemma pairs_append (E O : ℕ → X) (s m n : ℕ) :
    pairs E O s (m+n) = pairs E O s m ++ pairs E O (s+m) n := by
  simp only [pairs, ← List.range'_append (step := 1) (m := m) (n := n),
    one_mul, List.flatMap_append]

lemma reflection (E O : ℕ → X) (s n : ℕ)
    (he : ∀ i j, i+j+1 = s+s+n → R (E i) (O j))
    (ho : ∀ i j, i+j+1 = s+s+n → R (O i) (E j)) :
    Erases R (pairs E O s n) := by
  induction n using Nat.twoStepInduction generalizing s with
  | zero => exact .nil
  | one => exact .insert [] [] (he s s rfl) .nil
  | more n ih _ =>
    have hi : Erases R (pairs E O (s+1) n) :=
      ih _ (fun i j h => he i j (by omega)) (fun i j h => ho i j (by omega))
    have hx := hi.wrap (ho s (s+1+n) (by omega))
    have hy := hx.wrap (he s (s+1+n) (by omega))
    rw [pairs, List.range'_succ, List.range'_concat]
    simpa [pairs] using hy

lemma pairs_value (f : X → ℤ) (E O : ℕ → X) (n : ℕ) :
    alternating f (pairs E O 0 n) = ∑ i ∈ Finset.range n, (f (E i) - f (O i)) := by
  have h (m : ℕ) (w : List X) :
      alternating f (pairs E O 0 m ++ w) = alternating f (pairs E O 0 m) + alternating f w := by
    have ha (l : List ℕ) : alternating f (l.flatMap (fun i => [E i, O i]) ++ w) =
        alternating f (l.flatMap (fun i => [E i, O i])) + alternating f w := by
      induction l with
      | nil => simp [alternating]
      | cons i l ih =>
        simp only [List.flatMap_cons, List.cons_append, List.nil_append, alternating, ih]
        ring
    exact ha _
  induction n with
  | zero => simp [pairs, alternating]
  | succ n ih =>
    rw [pairs_append E O 0 n 1, h, ih, Finset.sum_range_succ]
    simp [pairs, alternating]

end CayleyGame
