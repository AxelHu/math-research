import CutOverlaps.SliceChain

/-! A localized potential, measured in bits. The price of
splitting the full entropy is paid once for the entire word. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts
namespace CutOverlaps.Chunk
open Cells

variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    (p : Process A) {B : Set (Path A)}

theorem join_words (n m : ℕ) :
    words A (n+m) = (words A n).pair (Grid.moved (words A m) n) := by
  apply Cells.ext
  intro x
  refine subset_antisymm (split n m x) ?_
  intro y hit
  change block 0 (n+m) y = block 0 (n+m) x
  have h : block 0 n y = block 0 n x := hit.1
  have g : block 0 m (shift n y) = block 0 m (shift n x) := hit.2
  rw [TestGeometry.shifted,TestGeometry.shifted] at g
  funext i
  by_cases first : i.val < n
  · exact congrFun h ⟨i.val,first⟩
  have eq := congrFun g ⟨i.val-n,by omega⟩
  change y (((0:ℕ):ℤ)+i.val) = x (((0:ℕ):ℤ)+i.val)
  change y ((n:ℤ)+((i.val-n:ℕ):ℤ)) = x ((n:ℤ)+((i.val-n:ℕ):ℤ)) at eq
  rwa [show (n:ℤ)+((i.val-n:ℕ):ℤ) = ((0:ℕ):ℤ)+i.val by omega] at eq

def potential (B : Set (Path A)) (Z : Cells (Path A)) (n : ℕ) :=
  entropyOf p (words A n) - entropy p.law Bᶜ (words A n) (trivialCells A) -
    entropy p.law B (words A n) Z

theorem empty (Z : Cells (Path A)) : potential p B Z 0 = 0 := by
  have e : words A 0 = trivialCells A := by
    apply Cells.ext
    intro x
    ext y
    change block 0 0 y = block 0 0 x ↔ True
    exact iff_true_intro (funext fun i => Fin.elim0 i)
  have z (D : Set (Path A)) (P : Cells (Path A)) :
      entropy p.law D (trivialCells A) P = 0 := by
    have eq : P.pair (trivialCells A) = P := by rw [Cells.pair_comm,pair_trivial]
    simp [entropy,score,eq]
  rw [potential,e,entropyOf,z,z,z,sub_zero,sub_zero]

theorem ceiling (mB : MeasurableSet B) (Z : Cells (Path A)) (n : ℕ) :
    potential p B Z n ≤ (∫ x in B, score p.law univ Z (trivialCells A) x ∂p.law) + 1 := by
  let W := words A n
  have a := split_loss p.law mB W (trivialCells A)
  have b := balance p.law B W (trivialCells A) Z
  rw [pair_trivial,pair_trivial] at b
  have nn := entropy_nonneg p.law mB Z W
  have low := predict p.law mB MeasurableSet.univ (subset_univ _) Z
    (show (trivialCells A).refines (trivialCells A) from fun _ => Subset.rfl)
  unfold potential entropyOf
  dsimp only [W] at a b nn
  linarith only [a,b,nn,low]

end CutOverlaps.Chunk
