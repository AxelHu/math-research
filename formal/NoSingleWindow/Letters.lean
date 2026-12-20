import NoSingleWindow.Visible
import Mathlib.Data.Set.Card

namespace NoSingleWindow
open Finset

/-- An input (a,p) with a dummy first bit. The initial state p(0) is free.
Only the visible pairs, not the number of their representations, are counted. -/
def letters (d n : ℕ) : Set (Fin n → ℕ × ℕ) :=
  {y | ∃ (a p : ℕ → ℕ), a 0 = 0 ∧
    (∀ k ≤ n, a k ≤ 1 ∧ a k + p k ≤ d) ∧
    ∀ i : Fin n, y i = (a (i.val+1), p (i.val+1) + p i.val)}

theorem letters_eq (d n : ℕ) :
    letters d n = ↑((univ : Finset (Chain d n)).image Chain.output) := by
  ext y
  constructor
  · rintro ⟨a, p, ha, h, he⟩
    obtain ⟨x, hx⟩ := Chain.realize_rows p a ha h
    apply mem_image.mpr
    refine ⟨x, mem_univ _, ?_⟩
    funext i
    rw [he, Chain.output, hx (i.val+1) i.isLt, hx i.val i.isLt.le]
    have ha₀ := h i.val i.isLt.le
    have ha₁ := h (i.val+1) i.isLt
    apply Prod.ext <;> simp only <;> omega
  · intro hy
    obtain ⟨x, _, rfl⟩ := mem_image.mp hy
    exact ⟨(fun k => x.raw k % 2), (fun k => x.raw k / 2),
      by simp [Chain.raw, Chain.row], fun k _ => Chain.raw_legal x k, fun _ => rfl⟩

theorem count_letters (d n : ℕ) :
    (letters d n).Finite ∧
    (letters d n).ncard = (d+1) * (2*d+1)^n - d * (2*d-1)^n := by
  rw [letters_eq, Set.ncard_coe_finset, Chain.card_output]
  exact ⟨Finset.finite_toSet _, rfl⟩

end NoSingleWindow
