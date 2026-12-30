module
public import CommutingLifts.FusionCharactersOrders
public import Mathlib.Logic.Equiv.Defs

/-!
# Bijection from the interleaved ballot tests to two ordinary ballot lists
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace FusionCharacters

open Finset
open scoped Classical

variable {n m : ℕ} {α β ν : Row}

theorem Mixed.sort_base (p : Mixed n m α β ν) (i : ℕ) (hi : i ≤ n) :
    p.sort.A i = p.grid i 0 := by
  change p.grid (min i n) 0 = _
  rw [min_eq_left hi]

theorem Mixed.sort_top (p : Mixed n m α β ν) (j : ℕ) (hj : j ≤ n) :
    p.sort.B j = p.grid n j := by
  change p.grid n (min j n) = _
  rw [min_eq_left hj]

theorem Mixed.mix_sort (p : Mixed n m α β ν) : p.sort.mix = p := by
  have eq := (p.sort.tiled.agree p.tiled).equivalence.mpr
  have a (i : ℕ) (hi : i ≤ n) := (p.sort.base i hi).trans (p.sort_base i hi)
  have b (i : ℕ) (hi : i ≤ n) := (p.sort.top i).trans (p.sort_top i hi)
  specialize eq fun i hi => ⟨⟨a i hi.le, a (i+1) hi⟩, b i hi.le, b (i+1) hi⟩
  apply Mixed.ext
  · funext i
    by_cases hi : i < n
    · exact (eq i hi).1.1.trans (diagonal_even _ _ _)
    · exact (p.sort.mix.finish i (by omega)).trans (p.finish i (by omega)).symm
  · funext i
    by_cases hi : i < n
    · exact (eq i hi).1.2.trans (diagonal_odd _ _ _)
    · exact (p.sort.mix.extra i (by omega)).trans (p.extra i (by omega)).symm

theorem Ordered.sort_mix (p : Ordered n m α β ν) : p.mix.sort = p := by
  have eq := (p.mix.tiled.agree p.tiled).equivalence.mp
  have a (i : ℕ) : p.mix.grid i i = p.grid i i := diagonal_even _ _ _
  have b (i : ℕ) : p.mix.grid (i+1) i = p.grid (i+1) i := diagonal_odd _ _ _
  specialize eq fun i _ => ⟨⟨a i, b i⟩, b i, a (i+1)⟩
  have hbase (i : ℕ) (hi : i ≤ n) : p.mix.sort.A i = p.A i := by
    rw [p.mix.sort_base i hi, ← p.base i hi]
    by_cases h : i < n
    · exact (eq i h).1.1
    · cases i with
      | zero => exact a 0
      | succ i => exact (eq i (by omega)).1.2
  apply Ordered.ext
  · funext i
    by_cases hi : i ≤ n
    · exact hbase i hi
    · rw [p.mix.sort.extra i (by omega), p.extra i (by omega)]
      exact hbase n le_rfl
  · funext j
    by_cases hj : j < n
    · rw [p.mix.sort_top j hj.le, ← p.top j]
      exact (eq j hj).2.1
    · rw [p.mix.sort.finish j (by omega), p.finish j (by omega)]

/-- Two separate ballot words and the interleaved local tests count
the same objects. Both inverses are included. -/
def shuffle (n m : ℕ) (α β ν : Row) :
    Mixed n m α β ν ≃ Ordered n m α β ν where
  toFun := Mixed.sort
  invFun := Ordered.mix
  left_inv := Mixed.mix_sort
  right_inv := Ordered.sort_mix

end FusionCharacters

end
end CommutingLifts
