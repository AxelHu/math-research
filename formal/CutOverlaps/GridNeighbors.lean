import CutOverlaps.GridCoding
import CutOverlaps.ShortLists

/-! Within one mesh in each coordinate there are at most 3^d
possible labels. Within the smaller safety radius all labels
agree unless the actual point is close to a grid boundary. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Phase

theorem radius_le (k : ℕ) : radius k ≤ period k := by
  rcases Nat.eq_zero_or_pos k with rfl|h
  · simpa [radius] using (period_pos 0).le
  have t : (1:ℝ) ≤ k := by exact_mod_cast h
  exact div_le_self (period_pos k).le (by linarith only [t])

def count (I : Type*) [Fintype I] := 3 ^ Fintype.card I

theorem count_pos (I : Type*) [Fintype I] : 0 < count I := by unfold count; positivity

namespace Coding
open Grid

variable {A I : Type*} [MeasurableSpace A] [Fintype I] (g : Coding A I)
    {i k : ℕ} {P : Cells (Path A)}

def precision (P : Cells (Path A)) (i : ℕ) (r : ℝ) :=
  ∀ x y, y ∈ P.atPoint x → ∀ j, |g.value (shift i x) j - g.value (shift i y) j| ≤ r

theorem lists (θ : ℝ) (h : g.precision P i (period k)) :
    Cells.Lists (Grid.moved (g.cell θ k) i) P (count I) := by
  intro x
  let z := g.label θ k (shift i x)
  let U (e : I → Fin 3) := {y : Path A | g.label θ k (shift i y) =
    fun j => z j + ((e j).val:ℤ) - 1}
  refine ⟨Finset.univ.image U,Finset.card_image_le.trans ?_,?_⟩
  · simp [count]
  intro y hy
  let w := g.label θ k (shift i y)
  have lo (j) : z j ≤ w j + 1 := neighbor_le (h x y hy j)
  have hi (j) : w j ≤ z j + 1 := neighbor_le (by rw [abs_sub_comm]; exact h x y hy j)
  let e : I → Fin 3 := fun j => ⟨(w j + 1 - z j).toNat,by have := hi j; omega⟩
  have eq : w = fun j => z j + ((e j).val:ℤ) - 1 := by
    funext j
    have := lo j
    dsimp only [e]
    omega
  refine Finset.mem_image.mpr ⟨e,Finset.mem_univ _,?_⟩
  change {u : Path A | g.label θ k (shift i u) = _} =
    {u : Path A | g.label θ k (shift i u) = w}
  rw [eq]

theorem safe_lists (θ : ℝ) (h : g.precision P i (radius k)) :
    Cells.Lists (Grid.moved (g.cell θ k) i) P (count I) :=
  g.lists θ (fun x y hy j => (h x y hy j).trans (radius_le k))

theorem safe_read (θ : ℝ) (h : g.precision P i (radius k)) :
    ∀ x ∉ shift i ⁻¹' edge g.value k θ (radius k), P.atPoint x ⊆
      (Grid.moved (g.cell θ k) i).atPoint x := by
  intro x hx y hy
  apply g.cell_iff.mpr
  intro j
  exact (no_edge (fun e => hx (mem_iUnion.mpr ⟨j,e⟩)) (h x y hy j)).symm

theorem moved_zero (P : Cells (Path A)) : Grid.moved P 0 = P := by
  have eq : shift (A := A) ((0:ℕ):ℤ) = id := by
    funext x j
    simp only [shift,Nat.cast_zero,add_zero,id_eq]
  apply Cells.ext
  intro x
  change shift ((0:ℕ):ℤ) ⁻¹' P.atPoint (shift ((0:ℕ):ℤ) x) = _
  rw [eq]
  rfl

end Coding
end CutOverlaps.Phase
