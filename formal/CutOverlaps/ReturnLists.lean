import CutOverlaps.BranchEndpoints
import CutOverlaps.RawFilling
import CutOverlaps.ReturnGeometry

/-! Finite comparison lists with one prescribed alternative
spelling at each target. Only the length through the first return
enters a test. Later target and guard data are not prescribed. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts
namespace CutOverlaps.Components

variable {A X Y : Type*} [MetricSpace X] [MetricSpace Y] [CompactSpace X]
    {f : A → Action X} {g : Extension f Y} {x y : Path A} {B : ℝ} {c n s i l t : ℕ}

def successful (g : Extension f Y) (B : ℝ) (N n s t : ℕ)
    (w : Alternatives A n t) : Set (Path A) :=
  {x | ∃ y,
    alternatives n s 0 t y = w ∧
    (∀ j < t+2, dist (part f (j*s) n x) (part f (j*s) n y) ≤ tolerance (magnitude N)) ∧
    (∀ j < t+1, block (j*s+n) (s-n) x = block (j*s+n) (s-n) y) ∧
    firstReturn (returns g B (magnitude N) n s x y) (t+2)}

theorem move_block (x : Path A) (l s j u n : ℕ) :
    block (j*s+u) n (shift ((l:ℤ)*s) x) = block ((l+j)*s+u) n x := by
  funext a
  simp only [block,shift]
  push_cast
  congr 1
  ring

theorem move_alternatives (x : Path A) (l s n t : ℕ) :
    alternatives n s 0 t (shift ((l:ℤ)*s) x) = alternatives n s l t x := by
  funext j
  simpa [alternatives] using move_block x l s j.val 0 n

omit [CompactSpace X] in
theorem move_part (f : A → Action X) (x : Path A) (l s j n : ℕ) :
    part f (j*s) n (shift ((l:ℤ)*s) x) = part f ((l+j)*s) n x := by
  unfold part
  rw [shift_twice]
  congr 2
  push_cast
  ring

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]

theorem successful_at (h : y ∈ (context f c n s i l).atPoint x) (len : t < 2^i-l-1)
    (first : firstReturn (returns g B (scale c n i) n s
      (shift ((l:ℤ)*s) x) (shift ((l:ℤ)*s) y)) (t+2)) :
    shift ((l:ℤ)*s) x ∈ successful g B (width c n i) n s t (alternatives n s l t y) := by
  refine ⟨shift ((l:ℤ)*s) y,move_alternatives _ _ _ _ _,?_,?_,first⟩
  · intro j hj
    rw [move_part,move_part,dist_comm]
    exact target_close (f := f) (s := s) (i := i) (k := 2^i) (c := c) (n := n)
      h.1.1 (l+j) (by omega)
  · intro j hj
    rw [move_block,move_block]
    exact Eq.symm (Cells.mem_list.mp h.1.1.2 (l+j) (by omega))

end CutOverlaps.Components
