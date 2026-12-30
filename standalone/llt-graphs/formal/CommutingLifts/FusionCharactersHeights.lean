module
public import CommutingLifts.FusionCharactersDecode

/-!
# The shortened graph height bijection with ordinary LR tableaux
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace FusionCharacters

open Finset
open scoped Classical

/-- All chains and heights at a prescribed target. The successive
differences l(i+1)-l(i) are the columns c of the cell array, hence
mass (l i) (l (i+1)) a is the vertex value after a letters.
The inequalities enforce interlacing without an extra assumption. -/
@[ext] structure Heights (n : ℕ) (α β ν : Row) where
  l : Path
  x : Path
  start : l 0 = 0
  finish : ∀ i ≥ n, l i = ν
  extra : ∀ i ≥ n, x i = 0
  padded : ∀ i < n, ∀ j ≥ n, l i j = 0 ∧ l (i+1) j = 0
  total : ∀ i < n, mass (l i) (l (i+1)) n = α i + β i
  target : ∀ i < n, x i n = α i - β i
  parity : ∀ i < n, Integral (l i) (l (i+1)) (x i)
  vertical : ∀ i < n, Vertical (l i) (l (i+1)) (x i)
  cross : ∀ i, i+1 < n → Cross (l i) (l (i+1)) (l (i+2)) (x i) (x (i+1))

variable {n : ℕ} {α β ν : Row}

def Mixed.heights (p : Mixed n n α β ν) : Heights n α β ν where
  l := p.l
  x i := if i < n then label (p.l i) (p.u i) (p.l (i+1)) else 0
  start := p.start
  finish := p.finish
  extra i hi := ite_eq_right (by omega)
  padded i hi j hj := ⟨(p.steps i hi).1.base j hj, (p.steps i hi).2.stop j hj⟩
  total i hi := (label_end (p.steps i hi).1 (p.steps i hi).2).1
  target i hi := by
    rw [ite_eq_left hi]
    exact (label_end (p.steps i hi).1 (p.steps i hi).2).2
  parity i hi := by rw [ite_eq_left hi]; exact label_integral _ _ _
  vertical i hi := by
    rw [ite_eq_left hi, vertical_iff]
    exact ⟨(p.steps i hi).1.hor, (p.steps i hi).2.hor⟩
  cross i hi := by
    rw [ite_eq_left (show i < n by omega), ite_eq_left hi, cross_iff]
    exact p.tests i hi

def Heights.mix (p : Heights n α β ν) : Mixed n n α β ν where
  l := p.l
  u i := if i < n then decode (p.l i) (p.l (i+1)) (p.x i) else ν
  start := p.start
  finish := p.finish
  extra i hi := ite_eq_right (by omega)
  steps i hi := by
    rw [ite_eq_left hi]
    exact (p.parity i hi).steps (p.vertical i hi) (fun j hj => (p.padded i hi j hj).1)
      (fun j hj => (p.padded i hi j hj).2) (p.total i hi) (p.target i hi)
  tests i hi := by
    have h := p.cross i hi
    have h₀ : i < n := by omega
    rw [← (p.parity i h₀).label_decode, ← (p.parity (i+1) hi).label_decode, cross_iff] at h
    unfold Paired mirror
    dsimp only
    rw [ite_eq_left h₀, ite_eq_left hi]
    exact h

theorem Heights.heights_mix (p : Heights n α β ν) : p.mix.heights = p := by
  apply Heights.ext
  · rfl
  · funext i
    by_cases hi : i < n
    · simp only [Mixed.heights, mix, ite_eq_left hi, (p.parity i hi).label_decode]
    · exact (p.mix.heights.extra i (by omega)).trans (p.extra i (by omega)).symm

theorem Mixed.mix_heights (p : Mixed n n α β ν) : p.heights.mix = p := by
  apply Mixed.ext
  · rfl
  · funext i
    by_cases hi : i < n
    · simp only [Heights.mix, heights, ite_eq_left hi, decode_label]
    · exact (p.heights.mix.extra i (by omega)).trans (p.extra i (by omega)).symm

def splitHeights (n : ℕ) (α β ν : Row) : Heights n α β ν ≃ Mixed n n α β ν where
  toFun := Heights.mix
  invFun := Mixed.heights
  left_inv := Heights.heights_mix
  right_inv := Mixed.mix_heights

/-- No cardinality assumption on either side. -/
def heightsLR (n : ℕ) (α β ν : Row) (h : Shape n α) :
    Heights n α β ν ≃ LR n α β ν :=
  (splitHeights n α β ν).trans (interleavedLR n α β ν h)

end FusionCharacters

end
end CommutingLifts
