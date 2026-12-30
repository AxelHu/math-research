module
public import CommutingLifts.RectanglesTransport

/-!
# Strict convexity of the sum of column pair counts under dominance
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Rectangles

open Finset

variable {r : ℕ}

/-- In a single column, a first-deficit transfer lowers the cost strictly. -/
theorem transfer_strict {c : ℕ} (M : Table r c) {i k : Fin r} {j : Fin c}
    (hd : M k j + 1 < M i j) : cost2 (transfer M i k j) < cost2 M := by
  have h : k ≠ i := by
    rintro rfl
    omega
  unfold cost2 transfer
  rw [value_edit, value_edit]
  simp only [edit, h, ite_false, add_zero]
  nlinarith

theorem strict_pairs (f g : Fin r → ℤ) (hf : ∀ i, 0 ≤ f i) (hg : Antitone g)
    (h : dominates f g) (hne : f ≠ g) :
    ∑ i, g i * (g i - 1) < ∑ i, f i * (f i - 1) := by
  let M : Table r 1 := fun i _ => f i
  have hm : positive M := fun i _ => hf i
  have hr : row M = f := by funext i; simp [row, M]
  have hd : dominates (row M) g := by rw [hr]; exact h
  obtain ⟨k, hk, hprev⟩ := first_deficit h hne
  obtain ⟨i, hik, hi⟩ := prior_surplus h k hk
  have hgap : M k 0 + 1 < M i 0 := by
    have := hg hik.le
    unfold M
    omega
  have hnew := transfer_dom M hd hik (by rw [hr]; exact hi)
    (by rw [hr]; exact hprev) 0
  obtain ⟨A, _, ha, _, hc⟩ :=
    realize_dominated _ (positive_transfer M hm (by omega : M k 0 < M i 0)) hg hnew
  have ht := hc.trans_lt (transfer_strict M hgap)
  have hh : (fun i => A i 0) = g := by simpa [row, funext_iff] using ha
  change (∑ i, g i * (g i - 1)) < _
  rw [← hh]
  simpa [cost2, value, M] using ht

end Rectangles

end
end CommutingLifts
