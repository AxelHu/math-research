import CutOverlaps.GridNeighbors
import CutOverlaps.Recovery

/-! Two geometric implications at a fixed coding. The only
metric hypothesis is an exponential distortion bound along a
common prefix. The two finite lists and their exceptional sets
are constructed from that hypothesis. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts
namespace CutOverlaps.Phase.Coding
open Grid

variable {A I : Type*} [MeasurableSpace A] {g : Coding A I}

def within (g : Coding A I) (x y : Path A) (r : ℝ) :=
  ∀ j, |g.value x j - g.value y j| ≤ r

structure Distortion (g : Coding A I) (D : ℕ) : Prop where
  backward : ∀ i x y r, block 0 i y = block 0 i x → 0 ≤ r →
    g.within x y r → g.within (shift i x) (shift i y) ((2:ℝ)^(D*(i+1))*r)
  forward : ∀ i x y r, block 0 i y = block 0 i x → 0 ≤ r →
    g.within (shift i x) (shift i y) r → g.within x y ((2:ℝ)^(D*(i+1))*r)

variable [Fintype I] {θ : ℝ} {k N i D : ℕ}

theorem within_of_cell {x y : Path A} (h : y ∈ (g.cell θ k).atPoint x) :
    g.within x y (period k) := fun j => close (((g.cell_iff).mp h j).symm)

omit [MeasurableSpace A] in
theorem shift_zero (x : Path A) : shift ((0:ℕ):ℤ) x = x := by
  funext i
  simp [shift]

variable [MeasurableSingletonClass A] [Fintype A]

theorem input_accuracy (d : g.Distortion D)
    (gap : (2:ℝ)^(D*(i+1)) * period (mid N) ≤ radius (low N)) :
    g.precision ((words A i).pair (g.cell θ (mid N))) i (radius (low N)) := by
  intro x y h j
  have raw := within_of_cell (g := g) (θ := θ) (k := mid N) (x := x) (y := y) h.2
  exact (d.backward i x y _ h.1 (period_pos _).le raw j).trans gap

theorem output_accuracy (d : g.Distortion D)
    (gap : (2:ℝ)^(D*(i+1)) * period (highLevel N) ≤ radius (fine N)) :
    g.precision ((words A i).pair (Grid.moved (g.cell θ (highLevel N)) i)) 0
      (radius (fine N)) := by
  intro x y h j
  have raw := within_of_cell (g := g) (θ := θ) (k := highLevel N)
    (x := shift i x) (y := shift i y) h.2
  rw [shift_zero,shift_zero]
  exact (d.forward i x y _ h.1 (period_pos _).le raw j).trans gap

end CutOverlaps.Phase.Coding
