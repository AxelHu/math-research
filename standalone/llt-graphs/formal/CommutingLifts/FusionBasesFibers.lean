module
public import CommutingLifts.FusionBasesOverlap

/-!
# Relative lift through an arbitrary directed elimination
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace FusionBases

open Finset
open scoped Classical

namespace Fiber

variable {ι τ : Type*}

structure Box (C s : ι → ι → ℤ) (B : τ → ι → ℤ) : Prop where
  paths : Paths s
  margin (t : τ) (i j : ι) : B t i - B t j + s i i - s i j ≤ C i j
  fixed (i j : ι) : 0 < s i j → ∀ t t', B t i - B t j = B t' i - B t' j

def update (D : Option ι → Option ι → ℤ) (k : ℤ) (i j : ι) : ℤ :=
  min (D (some i) (some j)) (D (some i) none + D none (some j) - k)

def restore (b : τ → ℤ) (B : τ → ι → ℤ) (t : τ) : Option ι → ℤ
  | none => b t
  | some i => B t i

/-- The same initial segment and all k new edges work for every terminal value. -/
theorem Box.lift [Fintype ι] [Nonempty ι] {s : ι → ι → ℤ} {B : τ → ι → ℤ}
    {D : Option ι → Option ι → ℤ} (diag : D none none = 0) {k : ℤ} (hk : 0 ≤ k)
    (h : Box (update D k) s B) :
    ∃ q a b, 0 ≤ a ∧ a ≤ s q q ∧
        Box D (graft s q a k) (restore b B) ∧
        ∀ t, ∃ j, b t = B t j + D none (some j) - k := by
  let L := fun t i => B t i + s i i - D (some i) none
  let U := fun t j => B t j + D none (some j) - k
  have maj (t i j) : L t i - U t j ≤ s i j := by
    have a := h.margin t i j
    simp only [update] at a
    dsimp only [L, U]
    omega
  have inv (i j) (p : 0 < s i j) (t t' : τ) :
      L t i - U t j = L t' i - U t' j := by
    have := h.fixed i j p t t'
    dsimp only [L, U]
    omega
  obtain ⟨q, a, b, good⟩ := select h.paths maj inv
  refine ⟨q, a, b, good.range.1, good.range.2, ?_, good.minimum⟩
  refine ⟨h.paths.graft good.range.1 hk, ?_, ?_⟩
  · rintro t (_|i) (_|j) <;> simp only [restore, graft]
    · omega
    · have y := good.upper t j
      dsimp only [U] at y
      omega
    · have y := good.lower t i
      dsimp only [L] at y
      omega
    · exact (h.margin t i j).trans (min_le_left _ _)
  · rintro (_|i) (_|j) p t t' <;> simp only [graft, restore] at *
    · omega
    · have y := h.fixed q j (by omega) t t'
      rw [good.anchored (by omega) t, good.anchored (by omega) t']
      dsimp only [U]
      omega
    · have y := h.fixed i q (by omega) t t'
      rw [good.anchored (by omega) t, good.anchored (by omega) t']
      dsimp only [U]
      omega
    · exact h.fixed _ _ p _ _

/-- A distinct fresh cut comes from every new depth. None of its old
coordinates survive before the subsequent restoration steps. -/
theorem fresh_cut {s : ι → ι → ℤ} {q : ι} {a k r : ℤ}
    (hr : a < r) (ht : r ≤ a+k) :
    cut (graft s q a k) none r = {none} := by
  ext x
  cases x with
  | none => exact iff_of_true ht rfl
  | some i =>
    have h : ¬ r ≤ min a (s q i) := by omega
    simp [cut, graft, h]

end Fiber

end FusionBases

end
end CommutingLifts
