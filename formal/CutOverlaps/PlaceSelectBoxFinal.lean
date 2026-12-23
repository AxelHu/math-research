import CutOverlaps.HistorySetsChartResult

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}


open DistinctPressure.Pressure.Covers
open scoped NNReal ENNReal

namespace Change
variable {U : Set ℂ} {g : A → ℂ → ℂ} {h k : ℂ → ℂ}
    {F : RealMultipliers.OpenFamily Ω φ} {G : RealMultipliers.OpenFamily U g}
    (C : Change F G h k)

include C

theorem box_le (c : Core F K) : upperBox (h '' K) ≤ upperBox K := by
  obtain ⟨B,pb,upper⟩ := AnalyticOverlaps.Field.compact_upper c.compact (C.hol.mono c.sub)
  refine le_iInf fun s => le_iInf fun hs => le_iInf fun base => upper_le _ hs ?_
  obtain ⟨Z,hZ⟩ := base
  refine ⟨Z*(1+B)^s,fun r p l => ?_⟩
  have pos : 0 < 1+B := by positivity
  let R : ℝ≥0 := ⟨r/(1+B:ℝ),by positivity⟩
  have rp : 0 < (R:ℝ) := div_pos p pos
  have eq : (R:ℝ)*(1+B) = r := div_mul_cancel₀ _ pos.ne'
  have rl : (R:ℝ) < 1 := (div_lt_one pos).mpr (by linarith)
  obtain ⟨m,bound,cost⟩ := hZ R rp rl
  obtain ⟨T,sub,_,cover,size⟩ := exists_set_encard_eq_coveringNumber
    (ne_of_lt (bound.trans_lt (ENat.coe_lt_top _)))
  have image_cover : IsCover r (h '' K) (h '' T) := by
    apply IsCover.of_subset_iUnion_closedBall
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨y,hy,near⟩ := mem_iUnion₂.mp (cover.subset_iUnion_closedBall hx)
    apply mem_iUnion₂.mpr
    refine ⟨h y,mem_image_of_mem h hy,mem_closedBall.mpr ?_⟩
    have b : dist (h x) (h y) ≤ B*dist x y := by
      rw [dist_eq_norm,dist_eq_norm]
      exact upper y (sub hy) x hx
    linarith [mul_le_mul_of_nonneg_left (mem_closedBall.mp near) pb.le]
  refine ⟨m,(image_cover.coveringNumber_le_encard (image_mono sub)).trans
    ((encard_image_le h T).trans (size.le.trans bound)),?_⟩
  rw [←eq,Real.mul_rpow rp.le pos.le,←mul_assoc]
  exact mul_le_mul_of_nonneg_right cost (by positivity)

theorem box_eq (c : Core F K) : upperBox (h '' K) = upperBox K := by
  refine le_antisymm (C.box_le c) ?_
  simpa only [C.undo c] using C.reverse.box_le (C.image c)

end Change

end CutOverlaps.History.Sets
