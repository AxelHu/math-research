module
public import CommutingLifts.FusionCharactersStep

/-!
# The two strip orders with arbitrary lengths, zero padding and empty strips
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace FusionCharacters

open Finset
open scoped Classical

/-- The interleaved order A₁,B₁,A₂,B₂,... .  The lists of partitions
are extended by the final shape after the last strip. -/
@[ext] structure Mixed (n m : ℕ) (α β ν : Row) where
  l : Path
  u : Path
  start : l 0 = 0
  finish : ∀ i ≥ n, l i = ν
  extra : ∀ i ≥ n, u i = ν
  steps : ∀ i < n, Step m (α i) (l i) (u i) ∧ Step m (β i) (u i) (l (i+1))
  tests : ∀ i, i+1 < n → Paired l u i

/-- Two lists of strips, each with ordinary consecutive ballot conditions. -/
@[ext] structure Ordered (n m : ℕ) (α β ν : Row) where
  A : Path
  B : Path
  start : A 0 = 0
  join : A n = B 0
  extra : ∀ i ≥ n, A i = A n
  finish : ∀ i ≥ n, B i = ν
  steps : ∀ i < n, Step m (α i) (A i) (A (i+1)) ∧ Step m (β i) (B i) (B (i+1))
  tests : ∀ i, i+1 < n → Ballot (A i) (A (i+1)) (A (i+2)) ∧ Ballot (B i) (B (i+1)) (B (i+2))

variable {n m : ℕ} {α β ν : Row}

def Mixed.grid (p : Mixed n m α β ν) := diagonal p.l p.u
def Ordered.grid (p : Ordered n m α β ν) := separate p.A p.B n

theorem Mixed.tiled (p : Mixed n m α β ν) : Tiled n p.grid :=
  diagonal_tiled p.l p.u n

theorem Ordered.tiled (p : Ordered n m α β ν) : Tiled n p.grid :=
  separate_tiled p.A p.B n

@[simp] theorem Mixed.diag_eq (p : Mixed n m α β ν) : diag p.grid = p.l :=
  funext (diagonal_even p.l p.u)

@[simp] theorem Mixed.seam_eq (p : Mixed n m α β ν) : seam p.grid = p.u :=
  funext (diagonal_odd p.l p.u)

theorem Ordered.base (p : Ordered n m α β ν) (i : ℕ) (hi : i ≤ n) :
    p.grid i 0 = p.A i := separate_base p.join i hi

theorem Ordered.top (p : Ordered n m α β ν) (j : ℕ) : p.grid n j = p.B j :=
  separate_top _ _ _ _

def Mixed.sort (p : Mixed n m α β ν) : Ordered n m α β ν where
  A i := p.grid (min i n) 0
  B j := p.grid n (min j n)
  start := by simp only [Nat.zero_min, grid, diagonal_even, p.start]
  join := by simp
  extra i h := by simp [min_eq_right h]
  finish i h := by rw [min_eq_right h, grid, diagonal_even, p.finish n le_rfl]
  steps i hi := by
    rw [min_eq_left hi.le, min_eq_left (show i+1 ≤ n by omega)]
    refine (p.tiled.step m α β).equivalence.mp ?_ i hi
    intro j hj
    change Step m (α j) (diag p.grid j) (seam p.grid j) ∧
      Step m (β j) (seam p.grid j) (diag p.grid (j+1))
    rw [p.diag_eq, p.seam_eq]
    exact p.steps j hj
  tests i hi := by
    rw [min_eq_left (show i ≤ n by omega), min_eq_left hi.le,
      min_eq_left (show i+2 ≤ n by omega)]
    apply (p.tiled.paired hi).mp
    rw [p.diag_eq, p.seam_eq]
    exact p.tests i hi

def Ordered.mix (p : Ordered n m α β ν) : Mixed n m α β ν where
  l := diag p.grid
  u := seam p.grid
  start := (p.base 0 (by omega)).trans p.start
  finish i hi := by
    change separate p.A p.B n i i = ν
    simp only [separate, Nat.sub_eq_zero_of_le hi, corner]
    exact p.finish i hi
  extra i hi := by
    change separate p.A p.B n (i+1) i = ν
    simp only [separate, Nat.sub_eq_zero_of_le (show n ≤ i+1 by omega), corner]
    exact p.finish i hi
  steps i hi := by
    refine (p.tiled.step m α β).equivalence.mpr ?_ i hi
    intro j hj
    rw [p.base j hj.le, p.base (j+1) (by omega), p.top, p.top]
    exact p.steps j hj
  tests i hi := by
    apply (p.tiled.paired hi).mpr
    unfold TestA TestB
    rw [p.base i (by omega), p.base (i+1) hi.le, p.base (i+2) (by omega),
        p.top, p.top, p.top]
    exact p.tests i hi

end FusionCharacters

end
end CommutingLifts
