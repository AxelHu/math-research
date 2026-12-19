import MultiplicativeConvolutions.DifferentialTransversality
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! A finite box cover yields a union of thin normalized row-space tubes.
The same bound applies for every invertible state whose inverse norm
is uniformly bounded. -/
noncomputable section
namespace MultiplicativeConvolutions.RowTubeBoxUnion
open Set Finset Metric MeasureTheory MeasureTheory.Measure

variable {X Y : Type*} [MeasurableSpace X]
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def unitDir (v : Y) : Y := ‖v‖⁻¹ • v

theorem unitDir_norm {v : Y} (hv : v≠0) : ‖unitDir v‖=1 := by
  rw [unitDir,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hv)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

theorem normalized_row_near {W : Submodule ℝ Y} {v w : Y} (hw : w∈W)
    {L U : ℝ} (hL : 0<L) (hv : L≤‖v‖) (hU : 0≤U) (hDiff : ‖v-w‖≤U) :
    Metric.infDist (unitDir v) W≤U/L := by
  have hw' : ‖v‖⁻¹ • w∈W := W.smul_mem _ hw
  apply (Metric.infDist_le_dist_of_mem hw').trans
  rw [dist_eq_norm,unitDir,←smul_sub,norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (hL.trans_le hv)),←div_eq_inv_mul]
  exact div_le_div_of_nonneg_right hDiff (hL.trans_le hv).le |>.trans
    (div_le_div_of_nonneg_left hU hL hv)

theorem box_union_row_tubes (μ : Measure X) [IsFiniteMeasure μ] (K : Set X)
    (W : X→Submodule ℝ Y) (L : Y→L[ℝ]Y) (B : Finset Y)
    {α C D a R : ℝ} (hD : 0<D) (ha : 0<a) (hR : 0<R)
    (hLarge : 2*D≤a*R) (hC0 : 0≤C)
    (hTube : ∀ v : Y,‖v‖=1 → ∀ u>0,
      μ.real {x∈K | Metric.infDist v (W x)≤u}≤C*u^α) :
    μ.real {x∈K | ∃ c∈B,∃ w∈W x, a*R≤‖w‖ ∧ ‖L c-w‖≤D}
      ≤ (B.card:ℝ)*(C*((2*D/a)/R)^α) := by
  classical
  let u := (2*D/a)/R
  have hu : 0<u := by dsimp [u]; positivity
  let good (c : Y) := a*R/2≤‖L c‖
  let bad (c : Y) := if good c then {x∈K | Metric.infDist (unitDir (L c)) (W x)≤u} else ∅
  have hTerm (c : Y) (hc : c∈B) : μ.real (bad c)≤C*u^α := by
    by_cases hd : good c
    · have hpos : 0<‖L c‖ := (show 0<a*R/2 by positivity).trans_le hd
      simpa only [bad,if_pos hd] using hTube (unitDir (L c)) (unitDir_norm (norm_pos_iff.mp hpos)) u hu
    · simp only [bad,if_neg hd,measureReal_empty]; positivity
  calc
    _ ≤ μ.real (⋃ c∈B,bad c) := by
      apply measureReal_mono (h₂:=measure_ne_top _ _)
      rintro x ⟨hx,c,hc,w,hw,hW,hNear⟩
      have hTri : ‖w‖≤‖L c‖+‖L c-w‖ := by
        have H := norm_sub_le (L c) (L c-w)
        rwa [sub_sub_cancel] at H
      have hd : good c := by dsimp [good]; linarith only [hTri,hW,hNear,hLarge]
      refine mem_iUnion.mpr ⟨c,mem_iUnion.mpr ⟨hc,?_⟩⟩
      rw [show bad c={x∈K | Metric.infDist (unitDir (L c)) (W x)≤u} by simp [bad,hd]]
      refine ⟨hx,(normalized_row_near hw (show 0<a*R/2 by positivity) hd hD.le hNear).trans_eq ?_⟩
      dsimp [u]
      field_simp
    _ ≤ ∑ c∈B,μ.real (bad c) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _c∈B,C*u^α := Finset.sum_le_sum hTerm
    _ = _ := by simp [u]

end MultiplicativeConvolutions.RowTubeBoxUnion
