import DependentRotations.WeakWord

/-! Exact finite-word marginals from the two one-letter consistency identities.
There is no independence assertion about letters of the same word. -/

noncomputable section
namespace DependentRotations.Mixing
open Finset

variable {α : Type*} [Fintype α] {p : List α → ℝ}

/-- Positive stationary cylinder weights. Normalization is part of WordSource. -/
structure StationaryWords (p : List α → ℝ) : Prop where
  pos : ∀ w, 0 < p w
  right : ∀ w, ∑ a : α, p (w ++ [a]) = p w
  left : ∀ w, ∑ a : α, p (a :: w) = p w

variable {E : Type*} [AddCommMonoid E]

theorem sum_words (i j : ℕ) (g : List α → E) :
    (∑ w : Fin (i+j) → α, g (List.ofFn w)) =
      ∑ u : Fin i → α, ∑ v : Fin j → α, g (List.ofFn u ++ List.ofFn v) := by
  rw [← Fintype.sum_prod_type (fun x : (Fin i → α) × (Fin j → α) =>
    g (List.ofFn x.1 ++ List.ofFn x.2))]
  symm
  refine Fintype.sum_equiv (Fin.appendEquiv i j) _ _ fun x => ?_
  change g _ = g (List.ofFn (Fin.append x.1 x.2))
  rw [List.ofFn_fin_append]

theorem sum_word_one (g : List α → E) :
    (∑ w : Fin 1 → α, g (List.ofFn w)) = ∑ a : α, g [a] := by
  let e : α ≃ (Fin 1 → α) :=
    { toFun := fun a _ => a
      invFun := fun w => w 0
      left_inv := fun _ => rfl
      right_inv := fun w => funext fun i => congrArg w (Subsingleton.elim 0 i) }
  symm
  refine Fintype.sum_equiv e _ _ fun a => ?_
  rw [List.ofFn_succ]
  simp [e]

namespace StationaryWords

theorem append_sum (h : StationaryWords p) (k : ℕ) (w : List α) :
    ∑ v : Fin k → α, p (w ++ List.ofFn v) = p w := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_words k 1 (fun l => p (w ++ l))]
    refine Eq.trans (sum_congr rfl ?_) ih
    intro u _
    rw [sum_word_one (fun l => p (w ++ (List.ofFn u ++ l)))]
    simpa only [List.append_assoc] using h.right (w ++ List.ofFn u)

theorem prepend_sum (h : StationaryWords p) (k : ℕ) (w : List α) :
    ∑ u : Fin k → α, p (List.ofFn u ++ w) = p w := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [add_comm k 1, sum_words 1 k (fun l => p (l ++ w)),
      sum_comm]
    refine Eq.trans (sum_congr rfl ?_) ih
    intro v _
    rw [sum_word_one (fun l => p (l ++ List.ofFn v ++ w))]
    simpa only [List.cons_append, List.nil_append] using h.left (List.ofFn v ++ w)

variable [Module ℝ E]

/-- Tests on a whole string, allowing vector-valued tests. -/
def mean (p : List α → ℝ) (n : ℕ) (g : List α → E) :=
  ∑ w : Fin n → α, p (List.ofFn w) • g (List.ofFn w)

theorem mean_take (h : StationaryWords p) {i n : ℕ} (hi : i ≤ n) (g : List α → E) :
    mean p n (fun w => g (w.take i)) = mean p i g := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
  unfold mean
  rw [sum_words i j (fun l => p l • g (l.take i))]
  refine sum_congr rfl fun u _ => ?_
  have ht (v : List α) : (List.ofFn u ++ v).take i = List.ofFn u := by
    simpa only [List.length_ofFn] using (List.take_left (l₁ := List.ofFn u) (l₂ := v))
  simp only [ht, ← sum_smul, h.append_sum]

theorem mean_drop (h : StationaryWords p) (i j : ℕ) (g : List α → E) :
    mean p (i+j) (fun w => g (w.drop i)) = mean p j g := by
  unfold mean
  rw [sum_words i j (fun l => p l • g (l.drop i)), sum_comm]
  refine sum_congr rfl fun v _ => ?_
  have ht (u : Fin i → α) : (List.ofFn u ++ List.ofFn v).drop i = List.ofFn v := by
    simpa only [List.length_ofFn] using
      (List.drop_left (l₁ := List.ofFn u) (l₂ := List.ofFn v))
  simp only [ht, ← sum_smul, h.prepend_sum]

theorem mean_block (h : StationaryWords p) {i j n : ℕ} (hij : i+j ≤ n)
    (g : List α → E) :
    mean p n (fun w => g ((w.drop i).take j)) = mean p j g := by
  simp only [List.take_drop]
  exact (h.mean_take hij (fun w => g (w.drop i))).trans (h.mean_drop i j g)

end StationaryWords
end DependentRotations.Mixing
