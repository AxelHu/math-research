import DependentRotations.WeakMarked

/-!
# Exact letter counts and cancellation in products of equal-count ratios
-/

noncomputable section
namespace DependentRotations.Mixing

variable {K α U : Type*} [Group K] [DecidableEq α]

abbrev Counts (α : Type*) := Multiplicative (α → ℤ)

def countMark (a : α) : Counts α :=
  Multiplicative.ofAdd (fun b => if a = b then 1 else 0)

def counts (w : List α) : α → ℤ := fun a => ↑(w.count a)

def markedLetter (v : α → K) (a : α) := (countMark a, v a)

theorem wordValue_counts (w : List α) :
    wordValue countMark w = Multiplicative.ofAdd (counts w) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change countMark a * wordValue countMark w = _
    rw [ih]
    change Multiplicative.ofAdd ((fun b => if a = b then (1:ℤ) else 0) + counts w) = _
    congr 1
    funext b
    by_cases he : a = b <;> simp [counts, he, add_comm]

theorem wordValue_marked (v : α → K) (w : List α) :
    wordValue (markedLetter v) w = (Multiplicative.ofAdd (counts w),wordValue v w) := by
  unfold markedLetter
  rw [wordValue_pair, wordValue_counts]

theorem ratioProd_marked (v : α → K) (w : U → List α) (l : List (U × U))
    (hc : ∀ q ∈ l, counts (w q.1) = counts (w q.2)) :
    ratioProd (fun u => wordValue (markedLetter v) (w u)) l =
      (1,ratioProd (fun u => wordValue v (w u)) l) := by
  induction l with
  | nil => rfl
  | cons u l ih =>
    have h₁ := hc u List.mem_cons_self
    have h₂ := ih (fun q h => hc q (List.mem_cons_of_mem _ h))
    change ((wordValue (markedLetter v) (w u.1))⁻¹ * wordValue (markedLetter v) (w u.2)) *
      ratioProd (fun u => wordValue (markedLetter v) (w u)) l = _
    rw [h₂, wordValue_marked, wordValue_marked, h₁]
    apply Prod.ext
    · simp
    · rfl

end DependentRotations.Mixing
