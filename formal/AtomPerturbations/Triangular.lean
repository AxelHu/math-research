import AtomPerturbations.Shape
import Mathlib.Tactic.LinearCombination

/-! Triangular coefficient observations on the exact gap and tail data. -/

noncomputable section
namespace AtomPerturbations

variable {α β : Type*}

/-- Earlier positive data, padded on the right. The zeroth entry is never read. -/
def earlier [Zero α] (f : ℕ → α) (n j : ℕ) : α :=
  if 1 ≤ j ∧ j < n then f j else 0

/-- A lower-order contribution can be any function of earlier data. -/
def readout [Zero α] [Add β] (row : ℕ → α → β)
    (lower : ℕ → (ℕ → α) → β) (f : ℕ → α) (n : ℕ) : β :=
  lower n (earlier f n) + row n (f n)

theorem FirstDifference.readout [Zero α] [AddLeftCancelSemigroup β]
    {f g : ℕ → α} {n : ℕ} (h : FirstDifference 1 f g n)
    {row : ℕ → α → β} (lower : ℕ → (ℕ → α) → β)
    (hne : row n (f n) ≠ row n (g n)) :
    FirstDifference 1 (AtomPerturbations.readout row lower f)
      (AtomPerturbations.readout row lower g) n := by
  have hp : ∀ i, i ≤ n → earlier f i = earlier g i := by
    intro i hi
    funext j
    unfold earlier
    split
    · rename_i hj
      exact h.2.2 j hj.1 (lt_of_lt_of_le hj.2 hi)
    · rfl
  refine ⟨h.1, ?_, ?_⟩
  · unfold AtomPerturbations.readout
    rw [hp n le_rfl]
    exact fun he => hne (add_left_cancel he)
  · intro i hi hil
    unfold AtomPerturbations.readout
    rw [hp i hil.le, h.2.2 i hi hil]

/-- Two response rows, such as two fixed masses or two mass coefficients. -/
structure Rows where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ

namespace Rows

def apply (A : Rows) (z : ℝ × ℝ) : ℝ × ℝ :=
  (A.a * z.1 + A.b * z.2, A.c * z.1 + A.d * z.2)

def det (A : Rows) : ℝ := A.a * A.d - A.b * A.c

theorem injective {A : Rows} (h : A.det ≠ 0) : Function.Injective A.apply := by
  intro x y he
  have h₁ := congrArg Prod.fst he
  have h₂ := congrArg Prod.snd he
  simp only [apply] at h₁ h₂
  apply Prod.ext
  · apply mul_left_cancel₀ h
    unfold det
    linear_combination A.d * h₁ - A.b * h₂
  · apply mul_left_cancel₀ h
    unfold det
    linear_combination A.a * h₂ - A.c * h₁

/-- Above m, only the tail column has to be visible. -/
theorem separates_tail (A : Rows) (h : A.b ≠ 0 ∨ A.d ≠ 0) {s t : ℝ}
    (he : A.apply (0, s) = A.apply (0, t)) : s = t := by
  simp only [apply, mul_zero, zero_add, Prod.mk.injEq] at he
  exact h.elim (fun hb => mul_left_cancel₀ hb he.1) (fun hd => mul_left_cancel₀ hd he.2)

end Rows

namespace Shape

variable {m : ℕ} {x y : Shape m}

/-- At a first different index, a rank-two test before the end of the
gap list, or a nonzero tail column afterwards, preserves that index. -/
theorem first_rows_difference {A : ℕ → Rows}
    (hdet : ∀ n, 1 ≤ n → n ≤ m → (A n).det ≠ 0)
    (htail : ∀ n, m < n → (A n).b ≠ 0 ∨ (A n).d ≠ 0)
    (lower : ℕ → (ℕ → ℝ × ℝ) → ℝ × ℝ)
    {n : ℕ} (h : FirstDifference 1 x.data y.data n) :
    FirstDifference 1 (readout (fun j => (A j).apply) lower x.data)
      (readout (fun j => (A j).apply) lower y.data) n := by
  apply h.readout lower
  intro he
  apply h.2.1
  by_cases hn : n ≤ m
  · exact Rows.injective (hdet n h.1 hn) he
  · simp only [data, if_neg hn] at he ⊢
    exact Prod.ext rfl ((A n).separates_tail (htail n (lt_of_not_ge hn)) he)

end Shape
end AtomPerturbations
