import CutOverlaps.HistorySetsChartPressure
import AnalyticOverlaps.FieldMetric

/-! It suffices to transfer the Hausdorff lower bound. All upper
bounds and the covering limit are then recovered on the source. -/

noncomputable section
open Set Filter Topology RealMultipliers MobiusOverlaps.Cuts
open scoped Classical Pointwise
namespace CutOverlaps.History.Sets
open DistinctPressure.Pressure
variable {A : Type*} {f : A → ℂ → ℂ} {Ω K : Set ℂ} {o x y : ℂ} {n m : ℕ}
    {a b : Function.End Ω}



variable {U : Set ℂ} {g : A → ℂ → ℂ} {h k : ℂ → ℂ} {s D : ℝ}
    {F : OpenFamily Ω f} {G : OpenFamily U g}

namespace Change
variable (C : Change F G h k)
include C

theorem dim_le (c : Core F K) : dimH (h '' K) ≤ dimH K := by
  obtain ⟨B,pb,upper⟩ := AnalyticOverlaps.Field.compact_upper c.compact (C.hol.mono c.sub)
  have lip : LipschitzOnWith ⟨B,pb.le⟩ h K := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [dist_eq_norm,dist_eq_norm]
    exact upper y hy x hx
  exact lip.dimH_image_le

theorem dim_eq (c : Core F K) : dimH (h '' K) = dimH K := by
  refine le_antisymm (C.dim_le c) ?_
  simpa only [C.undo c] using C.reverse.dim_le (C.image c)

variable [Fintype A] [Nonempty A]

theorem gap (c : Core F K) : Gap G (h '' K) D ↔ Gap F K D := by
  unfold Gap
  simp only [C.dim_eq c,C.pressure_eq c ENNReal.toReal_nonneg]

theorem transfer (c : Core F K) (geo : Shape Ω f D)
    (hs : 0 ≤ s) (zero : pressure K F s = 0) (in_chart : Result (h '' K) (min D s)) :
    Result K (min D s) := by
  by_contra bad
  have gap := (C.gap c).mpr ((c.gap_iff geo hs zero).mpr bad)
  exact ((C.image c).gap_iff (C.shape geo) hs ((C.pressure_eq c hs).trans zero)).mp gap in_chart

theorem selected (c : Core F K) (geo : Shape Ω f D)
    (hs : 0 ≤ s) (zero : pressure K F s = 0) (select : Selects G (h '' K) D) :
    Result K (min D s) :=
  C.transfer c geo hs zero
    ((C.image c).selected (C.shape geo) hs ((C.pressure_eq c hs).trans zero) select)

end Change

end CutOverlaps.History.Sets
