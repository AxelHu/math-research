import CutOverlaps.HistoryTailStationary

/-! The logarithmic derivative of each actual product is additive,
including at the endpoints, by uniqueness of the within derivative. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts DistinctPressure
open DistinctPressure.PacketGain Pressure Pressure.Interval
open scoped Classical
namespace CutOverlaps.History.Tail
open Cells Components Phase

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k l : ℕ} {a b c d e t : ℝ}
    {D : Distortion.Data G.map Line.segment}

def slope (U : Piece G) (x : unitInterval) :=
  CutOverlaps.bits |withinSlope U.value.val x|

theorem slope_eq {U : Piece G} {g : ℝ → ℝ} (h : Extends U.act g) (x : unitInterval) :
    slope U x = Source.loss g x := by
  rw [Source.loss,Real.norm_eq_abs,slope,h.within_eq]

theorem slope_live {U : Piece G} {g : ℝ → ℝ} (h : Extends U.act g) (x : unitInterval) :
    0 < ‖deriv g x‖ := by
  rw [Real.norm_eq_abs]
  exact pos_of_mul_pos_right (zero_lt_one.trans_le
    ((raw_charge (G := G) U.value.property).derivative h x)) (by positivity)

theorem slope_bounds (D : Distortion.Data G.map Line.segment) (U : Piece G)
    (x : unitInterval) : U.cost ≤ slope U x ∧ slope U x ≤ charge D U := by
  obtain ⟨w,hw⟩ := PacketGain.spelling (G := G) U.value.property
  rw [slope_eq (U := U) hw]
  refine ⟨?_,(word_scale D U.value.property).loss hw x⟩
  have le := hw.deriv_le x
  rw [← Real.norm_eq_abs] at le
  exact (show U.cost = CutOverlaps.bits (LipEnd.scale U.value.val) by
    rw [Piece.cost,Pressure.loss,Pressure.bits,CutOverlaps.bits,neg_div]
    rfl).le.trans (Angles.bits_mono (slope_live (U := U) hw x) le)

theorem slope_continuous (hol : ∀ i, AnalyticOnNhd ℝ (G.map i) unitInterval)
    (U : Piece G) : Continuous (slope U) := by
  obtain ⟨g,hg,analytic⟩ := analytic_product G hol U.value.property
  have he : slope U = fun x : unitInterval => Source.loss g x := funext (slope_eq (U := U) hg)
  rw [he]
  have h : Continuous (fun x : unitInterval => deriv g x) :=
    analytic.deriv.continuousOn.comp_continuous continuous_subtype_val (fun x => x.property)
  exact (h.norm.log fun x => (slope_live (U := U) hg x).ne').neg.div_const _

theorem slope_join (U V : Piece G) (x : unitInterval) :
    slope (U.join V) x = slope U (V.act x) + slope V x := by
  obtain ⟨w,hw⟩ := PacketGain.spelling (G := G) U.value.property
  obtain ⟨z,hz⟩ := PacketGain.spelling (G := G) V.value.property
  let f := composeMaps G.map U.length w
  let g := composeMaps G.map V.length z
  have hf : Extends U.act f := hw
  have hg : Extends V.act g := hz
  have eq : g x = (V.act x:ℝ) := (hg.agrees x).symm
  have mem : g x ∈ unitInterval := eq.symm ▸ (V.act x).property
  rw [slope_eq (U := U.join V) (hf.compose hg),slope_eq hf,slope_eq hg]
  unfold Source.loss CutOverlaps.bits
  rw [deriv_comp (x:ℝ) (hf.diff _ mem) (hg.diff _ x.property),eq,norm_mul,
    Real.log_mul (slope_live hf _).ne' (slope_live hg _).ne',neg_add,add_div]

theorem slope_empty (G : Generators σ) (x : unitInterval) : slope (Piece.empty G) x = 0 := by
  have h : Extends (Piece.empty G).act id := ⟨fun _ => rfl,fun _ _ => differentiableAt_id⟩
  rw [slope_eq h]
  simp [Source.loss,CutOverlaps.bits]

end CutOverlaps.History.Tail
