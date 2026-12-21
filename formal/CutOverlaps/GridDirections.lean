import CutOverlaps.AddNoise
import CutOverlaps.EndRegular
import CutOverlaps.GridTrace

/-! Independence is checked on the reference experiment by
specifying the input coordinates used by the finite readings.
No stochastic independence is requested of the retained law. -/

noncomputable section
open MeasureTheory Set MobiusOverlaps.Cuts
namespace CutOverlaps.Grid

variable {A S : Type*} [MeasurableSpace A] [MeasurableSpace S] {b : ℕ}
    {R R' : Cells (Path A × S)}

def onTail (b : ℕ) (R : Cells (Path A × S)) : Prop :=
  ∀ x y : Path A, ∀ s : S, (∀ i, (b:ℤ) ≤ i → x i = y i) →
    (y,s) ∈ R.atPoint (x,s)

theorem onTail.section_later (h : onTail b R) (z : Path A × S) (s : S) :
    later b ((fun x => (x,s)) ⁻¹' R.atPoint z) := by
  intro x y e
  have same := R.stable (h x y s e)
  change (x,s) ∈ R.atPoint z ↔ (y,s) ∈ R.atPoint z
  constructor
  · intro hx
    rw [←R.stable hx]
    exact h x y s e
  · intro hy
    rw [←R.stable hy,same]
    exact R.mem _

theorem onTail.pair (h : onTail b R) (g : onTail b R') : onTail b (R.pair R') :=
  fun x y s e => ⟨h x y s e,g x y s e⟩

theorem onTail.zero (h : onTail b R) : onTail 0 R :=
  fun x y s e => h x y s (fun i hi => e i (by omega))

theorem onTail.weaken (h : onTail b R) (r : R.refines R') : onTail b R' :=
  fun x y s e => r _ (h x y s e)

structure Directions (b : ℕ) (v : Observations (Path A × S)) where
  left : Cells (Path A)
  past_eq : v.past = left.read measurable_fst
  negative : ∀ x, earlier (left.atPoint x)
  tail : onTail b ((v.J.pair v.S).pair v.Y)
  grid : onTail 0 v.coarse

variable {p : Process A} {σ : Measure S} [IsProbabilityMeasure σ]
    {ξ : Measure (Future A)} [IsProbabilityMeasure ξ]
    [MeasurableSingletonClass A] [Fintype A] {v : Observations (Path A × S)}

theorem Directions.future [Nonempty A] (a : Directions b v) :
    Cells.Separate ((experiment p b ξ).prod σ)
      ((words A b).read measurable_fst) ((v.J.pair v.S).pair v.Y) := by
  apply separate_product
  intro z s
  exact independent_tail (block 0 b z.1) (a.tail.section_later z s)
    ((measurable_id.prodMk measurable_const) (((v.J.pair v.S).pair v.Y).meas z))

theorem Directions.past (a : Directions b v) :
    Cells.Separate ((experiment p b ξ).prod σ) v.past
      ((v.S.pair v.coarse).pair (((words A b).read measurable_fst).pair v.J)) := by
  have w : onTail (S := S) 0 ((words A b).read measurable_fst) := by
    intro x y s h
    change block 0 b y = block 0 b x
    funext i
    exact (h _ (by omega)).symm
  have js := a.tail.zero.weaken (Cells.fst _ _)
  have t := ((js.weaken (Cells.snd _ _)).pair a.grid).pair
    (w.pair (js.weaken (Cells.fst _ _)))
  rw [a.past_eq]
  apply separate_product
  intro z s
  apply independent_past (a.negative _) (t.section_later z s) (a.left.meas _)
  exact (measurable_id.prodMk measurable_const)
    (((v.S.pair v.coarse).pair (((words A b).read measurable_fst).pair v.J)).meas z)

end CutOverlaps.Grid
