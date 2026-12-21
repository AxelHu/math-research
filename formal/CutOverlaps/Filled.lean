import CutOverlaps.Exterior
import MobiusOverlaps.InsertWord

/-! Recording a finite label under every possible filling of the
target interval produces one finite exterior label. It can be
used even when the original label depends jointly on the exterior
and the coarse target class. -/

noncomputable section
open MeasureTheory Set MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Cells

variable {A : Type*} [MeasurableSpace A] [Fintype A] (n : ℕ)

def filled (P : Cells (Path A)) : Cells (Path A) where
  atPoint x := ⋂ w : Word A n,
    replaceWord 0 w ⁻¹' P.atPoint (replaceWord 0 w x)
  mem x := mem_iInter.mpr fun _ => P.mem _
  stable := by
    intro x y h
    refine iInter_congr fun w => ?_
    have e : replaceWord 0 w y ∈ P.atPoint (replaceWord 0 w x) := mem_iInter.mp h w
    rw [P.stable e]
  meas x := MeasurableSet.iInter fun w =>
    (P.meas _).preimage (measurable_replaceWord 0 w)
  finite := by
    let f := fun t : Word A n → P.parts => ⋂ w, replaceWord 0 w ⁻¹' (t w).val
    refine (finite_range f).subset ?_
    rintro _ ⟨x,rfl⟩
    exact ⟨fun w => ⟨P.atPoint (replaceWord 0 w x),
      P.finite.mem_toFinset.mpr (mem_range_self _)⟩,rfl⟩

theorem filled_exterior (P : Cells (Path A)) : exterior n (filled n P) := by
  intro x y h
  refine mem_iInter.mpr fun w => ?_
  have e : replaceWord 0 w y = replaceWord 0 w x := by
    funext j
    unfold replaceWord
    split
    · rfl
    · exact (h j (by omega)).symm
  change replaceWord 0 w y ∈ P.atPoint (replaceWord 0 w x)
  rw [e]
  exact P.mem _

def determined (C Y : Cells (Path A)) : Prop :=
  ∀ x y, agreeOff n x y → y ∈ C.atPoint x → y ∈ Y.atPoint x

variable {n} {C Y : Cells (Path A)}

theorem filled_refines (inside : ∀ x y, block 0 n y = block 0 n x → y ∈ C.atPoint x)
    (h : determined n C Y) :
    (C.pair (filled n Y)).refines Y := by
  intro x y hy
  let w := block 0 n x
  let z := replaceWord 0 w y
  have same : block 0 n z = block 0 n x := by
    funext i
    exact replaced 0 w y i
  have eq : replaceWord 0 w x = x := replaced_fixed (show x ∈ occurrence 0 w from fun _ => rfl)
  have e : z ∈ Y.atPoint (replaceWord 0 w x) := mem_iInter.mp hy.2 w
  rw [eq] at e
  have rest : agreeOff n y z := by
    intro j hj
    simp only [z,replaceWord,dif_neg (by omega : ¬ ((0:ℤ) ≤ j ∧ j < 0 + n))]
  have cp : z ∈ C.atPoint y := by
    rw [C.stable hy.1]
    exact inside x z same
  have f := h y z rest cp
  rw [←Y.stable e, Y.stable f]
  exact Y.mem _


theorem dominated_by_target (p : Process A) (X : Cells (Path A))
    (inside : ∀ x y, block 0 n y = block 0 n x → y ∈ C.atPoint x)
    (h : determined n C Y) :
    outside p n X C ≤ entropy p.law univ X Y :=
  (outside_le p n X C (filled_exterior n Y)).trans
    (entropy_mono p.law MeasurableSet.univ X (filled_refines inside h))

end CutOverlaps.Cells
