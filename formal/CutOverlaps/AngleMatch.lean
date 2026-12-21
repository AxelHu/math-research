import CutOverlaps.FrameRead
import CutOverlaps.GridCoding
import CutOverlaps.EndRegular

/-! Define the compatibility event, not an input test probability.
Only the continuation word and the reported point cell are read.
In particular no measurable choice of a compatible tail is needed. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts
namespace CutOverlaps.Angles
open Grid Phase

variable {A I : Type*} [MeasurableSpace A] [Nonempty A] [Fintype I]
    {b m l M : ℕ} {θ : ℝ}

def matchSet (d : Coding A I) (θ : ℝ) (M : ℕ)
    (u : Word A b) (H : Word A m) (D : Word A l → Set (Path A)) :=
  {x : Path A | ∃ y ∈ D (block (b+m) l x),
    frame u H (block (b+m) l x,y) ∈ (d.cell θ M).atPoint x}

variable {d : Coding A I} {u : Word A b} {H : Word A m} {D : Word A l → Set (Path A)}

theorem match_frame (v : Word A b) (G : Word A l) (y : Path A) :
    frame v H (G,y) ∈ matchSet d θ M u H D ↔
      ∃ z ∈ D G, frame u H (G,z) ∈ (d.cell θ M).atPoint (frame v H (G,y)) := by
  simp only [matchSet,mem_setOf_eq,frame_word]

theorem match_self (G : Word A l) (y : Path A) (hy : y ∈ D G) :
    frame u H (G,y) ∈ matchSet d θ M u H D :=
  (match_frame _ _ _).mpr ⟨y,hy,(d.cell θ M).mem _⟩

theorem match_later : later 0 (matchSet d θ M u H D) := by
  intro x y same
  have e : block (b+m) l x = block (b+m) l y := by
    funext i
    apply same
    omega
  have value := d.future x y (by simpa using same)
  simp only [matchSet,mem_setOf_eq,e,Coding.cell_iff,value]

omit [MeasurableSpace A] [Nonempty A] [Fintype I] in
theorem subblock {x y : Path A} (same : block b (m+l) x = block b (m+l) y) :
    block (b+m) l x = block (b+m) l y := by
  funext i
  have eq := congrFun same ⟨m+i.val,by omega⟩
  simpa only [block,Nat.cast_add,add_assoc] using eq

variable [Fintype A] [MeasurableSingletonClass A]

def observed (d : Coding A I) (θ : ℝ) (b m l M : ℕ) :=
  (continuation A b (m+l)).pair (d.cell θ M)

theorem match_visible {x y : Path A}
    (same : y ∈ (observed d θ b m l M).atPoint x) :
    y ∈ matchSet d θ M u H D ↔ x ∈ matchSet d θ M u H D := by
  have e := subblock (show block b (m+l) y = block b (m+l) x from same.1)
  simp only [matchSet,mem_setOf_eq,e,(d.cell θ M).stable same.2]

theorem match_measurable : MeasurableSet (matchSet d θ M u H D) :=
  cells_measurable (observed d θ b m l M) (fun _ hx _ same => (match_visible same).mpr hx)

end CutOverlaps.Angles
