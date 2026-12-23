import CutOverlaps.HistoryTailWald
import CutOverlaps.PacketGainRowList

/-! Finite grid entropy and its elementary comparison principles.
In particular an image of diameter at most a mesh costs at most log₂ 3
after conditioning on the associated record. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts DistinctPressure
open DistinctPressure.PacketGain Pressure Pressure.Interval
open scoped Classical
namespace CutOverlaps.History.Tail
open Cells Components Phase

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k l : ℕ} {a b c d e t : ℝ}
    {D : Distortion.Data G.map Line.segment}

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} {X Y : Cells Ω} {f : Ω → Ω'}

def H (μ : Measure Ω) (X : Cells Ω) := entropy μ univ X (blank Ω)

def level (μ : Measure unitInterval) (n : ℕ) := H μ (bins n)

theorem pull [IsFiniteMeasure μ] (mp : MeasurePreserving f μ ν) (X : Cells Ω') :
    H μ (X.read mp.measurable) = H ν X := by
  have h := read_entropy mp.measurable μ X (blank Ω')
  rw [mp.map_eq] at h
  exact h

theorem H_add [IsFiniteMeasure μ] (X Y : Cells Ω) :
    H μ (X.pair Y) = H μ X + entropy μ univ Y X := by
  rw [H,slice_chain μ MeasurableSet.univ,pair_unit,H]

theorem difference [IsFiniteMeasure μ] (h : X.refines Y) :
    H μ X = H μ Y + entropy μ univ X Y := by
  have e := H_add (μ := μ) Y X
  rwa [Cells.pair_comm,absorbed h] at e

theorem H_mono [IsFiniteMeasure μ] (h : X.refines Y) : H μ Y ≤ H μ X := by
  rw [difference h]
  exact le_add_of_nonneg_right (entropy_nonneg μ MeasurableSet.univ _ _)

theorem expense [IsFiniteMeasure μ] (X Y : Cells Ω) :
    H μ X ≤ H μ Y + entropy μ univ X Y :=
  (H_mono (μ := μ) (Y.snd X)).trans_eq (H_add Y X)

theorem H_pair [IsFiniteMeasure μ] (X Y : Cells Ω) :
    H μ (X.pair Y) ≤ H μ X + H μ Y := by
  rw [H_add]
  refine add_le_add le_rfl (entropy_mono μ MeasurableSet.univ Y ?_)
  intro x
  rw [blank_at]
  exact subset_univ _

theorem bin_dist {x y : unitInterval} (inCell : y ∈ (bins n).atPoint x) :
    dist x y ≤ period n := by
  rw [Subtype.dist_eq,Real.dist_eq]
  exact Phase.close ((bins_eq n x y).mp inCell).symm

theorem bill [IsProbabilityMeasure μ] {z : Ω → unitInterval} (me : Measurable z)
    (near : ∀ x y, y ∈ X.atPoint x → dist (z x) (z y) ≤ period n) :
    entropy μ univ ((bins n).read me) X ≤ three := by
  refine fixed_bill (f := fun x => (z x:ℝ)) (v := n) (θ := 0) μ
    (fun x y => bins_eq n (z x) (z y)) ?_
  intro x y h
  simpa only [Subtype.dist_eq,Real.dist_eq] using near x y h

theorem charge_level {μ : Measure Ω} [IsProbabilityMeasure μ]
    {z : Ω → unitInterval} {ρ : Measure unitInterval} (mp : MeasurePreserving z μ ρ)
    (near : ∀ x y, y ∈ X.atPoint x → dist (z x) (z y) ≤ period n) :
    level ρ n ≤ H μ X + three := by
  rw [level,←pull mp]
  exact (expense _ X).trans (add_le_add le_rfl (bill mp.measurable near))

end CutOverlaps.History.Tail
