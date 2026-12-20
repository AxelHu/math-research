import RealMultipliers.Windows

/-! Explicit certificates using adjacent transpositions. -/
namespace RealMultipliers.Blocks
variable {α : Type*}

/-- An explicit path of exactly n adjacent transpositions. This bounds the
minimum number of changes even if some transpositions exchange equal letters. -/
inductive Swaps : ℕ → List α → List α → Prop
  | refl (w : List α) : Swaps 0 w w
  | step (p : List α) (a b : α) (q : List α) :
      Swaps 1 (p ++ a :: b :: q) (p ++ b :: a :: q)
  | trans {m n : ℕ} {u v w : List α} : Swaps m u v → Swaps n v w → Swaps (m+n) u w

namespace Swaps
variable {u v x y : List α} {m n : ℕ}

theorem symm (h : Swaps m u v) : Swaps m v u := by
  induction h with
  | refl w => exact refl _
  | step p a b q => exact step p b a q
  | trans _ _ ih ig => rw [Nat.add_comm]; exact ig.trans ih

theorem context (h : Swaps m u v) (p q : List α) :
    Swaps m (p ++ u ++ q) (p ++ v ++ q) := by
  induction h with
  | refl w => exact refl _
  | step x a b y =>
    simpa only [List.append_assoc, List.cons_append] using step (p ++ x) a b (y ++ q)
  | trans _ _ ih ig => exact ih.trans ig

theorem append (h : Swaps m u v) (g : Swaps n x y) : Swaps (m+n) (u ++ x) (v ++ y) := by
  have h1 : Swaps m (u ++ x) (v ++ x) := h.context [] x
  have h2 : Swaps n (v ++ x) (v ++ y) := by simpa using g.context v []
  exact h1.trans h2

theorem move (a : α) (v : List α) : Swaps v.length (a :: v) (v ++ [a]) := by
  induction v with
  | nil => exact refl _
  | cons b v ih =>
    rw [List.length_cons, Nat.add_comm]
    have e : Swaps v.length (b :: a :: v) (b :: (v ++ [a])) := by
      simpa using ih.context [b] []
    exact (step [] a b v).trans e

theorem commute (u v : List α) : Swaps (u.length * v.length) (u ++ v) (v ++ u) := by
  induction u with
  | nil => simp only [List.length_nil, Nat.zero_mul, List.append_nil, List.nil_append]; exact refl _
  | cons a u ih =>
    rw [List.length_cons, Nat.succ_mul]
    have h1 : Swaps (u.length * v.length) (a :: (u ++ v)) (a :: (v ++ u)) := by
      simpa using ih.context [a] []
    have h2 : Swaps v.length (a :: (v ++ u)) (v ++ a :: u) := by
      simpa using (move a v).context [] u
    exact h1.trans h2

theorem exchange (h : Swaps m u v) (p q r : List α) :
    Swaps (m + m) (p ++ u ++ q ++ v ++ r) (p ++ v ++ q ++ u ++ r) := by
  have h1 := h.context p (q ++ v ++ r)
  have h2 := h.symm.context (p ++ v ++ q) r
  simp only [List.append_assoc] at h1 h2 ⊢
  exact h1.trans h2

theorem perm (h : Swaps m u v) : List.Perm u v := by
  induction h with
  | refl w => exact List.Perm.refl _
  | step p a b q => exact (List.Perm.swap b a q).append_left p
  | trans _ _ ih ig => exact ih.trans ig

end Swaps
end RealMultipliers.Blocks
