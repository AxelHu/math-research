import CutOverlaps.ProjectedRate

/-! The information of one fixed-size chunk with the observed
output grid. Exterior information pays for its preceding letters.
This argument works for any finite observation. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts
namespace CutOverlaps.Chunk
open Cells Components

variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] (p : Process A)

theorem at_start (n : ℕ) :
    Grid.moved (Grid.past A n) n = words A n := by
  apply Cells.ext
  intro x
  ext y
  have eq (z : Path A) : shift (-(n:ℤ)) (shift n z) = z := by
    funext i
    simp [shift]
  change block 0 (n+0) (shift (-(n:ℤ)) (shift n y)) =
    block 0 (n+0) (shift (-(n:ℤ)) (shift n x)) ↔ block 0 n y = block 0 n x
  rw [eq,eq,Nat.add_zero]

theorem before (n m : ℕ) :
    entropyOf p (words A m) - exteriorInfo p m ≤
      entropy p.law univ (Grid.moved (words A m) n) (words A n) := by
  have hist : exterior m (Grid.past A n) := by
    intro x y h
    apply Grid.mem_history.mpr
    intro i _ hi
    exact (h i (Or.inl (by omega))).symm
  have bound := outside_le p m (words A m) (trivialCells A) hist
  rw [pair_trivial] at bound
  rw [exteriorInfo,sub_sub_cancel,←at_start n]
  exact bound.trans_eq (pull_entropy (shift_preserving p n) (words A m) (Grid.past A n)).symm

theorem split (n m : ℕ) :
    (words A (n+m)).refines ((words A n).pair (Grid.moved (words A m) n)) := by
  intro x y h
  refine ⟨shorter_prefix (Nat.le_add_right n m) h,?_⟩
  change block 0 m (shift n y) = block 0 m (shift n x)
  rw [TestGeometry.shifted,TestGeometry.shifted]
  exact subword le_rfl h

def gain (Z : Cells (Path A)) (n : ℕ) := cmi p.law Z (words A n) (trivialCells A)

theorem add (Z : Cells (Path A)) (n m : ℕ) :
    gain p Z n + cmi p.law (Grid.moved (words A m) n) Z (words A n) ≤ gain p Z (n+m) := by
  rw [gain,cmi_symm p.law (Grid.moved _ _)]
  have le := cmi_right p.law (X := Z) (R := trivialCells A)
    (((trivialCells A).snd (words A (n+m))).trans (split (A := A) n m))
  rw [cmi_chain,pair_trivial] at le
  exact le

theorem increment (Z F : Cells (Path A)) (n m : ℕ)
    (cheap : entropy p.law univ (Grid.moved F n) ((words A n).pair Z) ≤ 2) :
    gain p Z n + (entropyOf p (words A m) - exteriorInfo p m -
      entropy p.law univ (words A m) F - 2) ≤ gain p Z (n+m) := by
  let U := Grid.moved (words A m) n
  have cost := observe_cost p.law U (words A n) Z (Grid.moved F n)
  have other := entropy_mono p.law MeasurableSet.univ U ((words A n).snd (Grid.moved F n))
  have eq : entropy p.law univ U (Grid.moved F n) = entropy p.law univ (words A m) F :=
    pull_entropy (shift_preserving p n) _ _
  refine le_trans (add_le_add le_rfl ?_) (add p Z n m)
  change _ ≤ entropy p.law univ U (words A n) - entropy p.law univ U ((words A n).pair Z)
  have step : entropyOf p (words A m) - exteriorInfo p m ≤
      entropy p.law univ U (words A n) := before p n m
  linarith only [cost,other,cheap,eq,step]

end CutOverlaps.Chunk
