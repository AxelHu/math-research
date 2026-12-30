module
public import CommutingLifts.FusionCharactersDeletion

/-!
# The interval rank is the least outgoing cost and metric deletion is a directed shortcut
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace FusionCharacters

open Finset
open scoped Classical

namespace Network

variable {ι : Type*}

/-- Twice the directed cost. -/
def twice (D : ι → ι → ℤ) (u : ι → ℤ) (i j : ι) : ℤ :=
  D i j + u i - u j

theorem Legal.nonneg {D : ι → ι → ℤ} {p u : ι → ℤ} (h : Legal D p u)
    (hd : Closed D p) (i j : ι) : 0 ≤ twice D u i j := by
  have a := h.2 j i
  rw [hd.symm] at a
  unfold twice
  omega

theorem Legal.even {D : ι → ι → ℤ} {p u : ι → ℤ} (h : Legal D p u)
    (hd : Closed D p) (i j : ι) : twice D u i j % 2 = 0 := by
  have a := h.1 i
  have b := h.1 j
  have c := hd.parity i j
  unfold twice
  omega

variable {D : Option ι → Option ι → ℤ} {p u : Option ι → ℤ}

theorem shortcut (D : Option ι → Option ι → ℤ) (u : Option ι → ℤ)
    (hd : Closed D p) (k : ℤ) (i j : ι) :
    twice (cut D k) (fun x => u (some x)) i j =
      min (twice D u (some i) (some j))
          (twice D u (some i) none + twice D u none (some j) - 2*k) := by
  simp only [twice, cut]
  rw [hd.symm none]
  omega

variable [Fintype ι] [Nonempty ι]

theorem min_out (h : Legal D p u) (hd : Closed D p) :
    2 * index D (fun i => u (some i)) (u none) =
      univ.inf' univ_nonempty (fun i => twice D u none (some i)) := by
  let x := fun i => u (some i)
  have fst : Legal D p (insertValue x (u none)) := by
    dsimp only [x]
    rw [restore]
    exact h
  have a := (hd.recover fst).2
  change 2 * index D x (u none) = _
  apply le_antisymm
  · apply le_inf'
    intro i _
    have b := lower_le D x i
    unfold lower at b
    change u (some i) - D (some i) none ≤ leftEnd D x at b
    dsimp only [twice]
    rw [hd.symm none]
    omega
  · obtain ⟨i,hi⟩ := attains D x
    refine (inf'_le _ (mem_univ i)).trans ?_
    change leftEnd D x = u (some i) - D (some i) none at hi
    dsimp only [twice]
    rw [hd.symm none]
    omega

/- Undoing the shortening subtracts no residual term except the
correction at the tail, in both orientations of an edge. -/
omit [Fintype ι] [Nonempty ι] in
theorem restore_cost (A B A' B' b b' : ℤ) :
    let d := A+B-(A'+B')-b-b'
    let x := A-B-b
    let y := A'-B'-b'
    d+x-y = 2*(A-A'-b) ∧ d+y-x = 2*(B-B'-b') := by
  dsimp only
  omega

end Network

end FusionCharacters

end
end CommutingLifts
