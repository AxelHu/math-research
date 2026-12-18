import Mathlib.Topology.MetricSpace.CoveringNumbers
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! A single fixed-resolution ball-mass cap can be enlarged with an
explicit dimension-dependent polynomial loss, by a disjoint packing. -/
noncomputable section
namespace ConditionalPowers.BallCover

open Set Metric MeasureTheory
open scoped ENNReal NNReal
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

theorem finite_ball_cover (z : V) (R : ℝ) (hR : 0 ≤ R) (r : ℝ≥0) (hr : 0<r) :
    ∃ C : Finset V, closedBall z R ⊆ ⋃ y ∈ C, closedBall y r ∧
      (C.card : ℝ≥0∞) ≤ ENNReal.ofReal ((1+2*R/r)^Module.finrank ℝ V) := by
  classical
  let A := closedBall z R
  have hA : IsCompact A := isCompact_closedBall z R
  have hHalf : r/2 ≠ 0 := ne_of_gt (div_pos hr (by norm_num))
  obtain ⟨D,_,hDf,hD⟩ := exists_finite_isCover_of_isCompact hHalf hA
  have hh : 2*(r/2) = r := by ring
  have hpack : packingNumber r A ≠ ⊤ := by
    have H := (packingNumber_two_mul_le_externalCoveringNumber (r/2) A).trans
      hD.externalCoveringNumber_le_encard
    rw [hh] at H
    exact ((lt_top_iff_ne_top.mpr (Set.encard_ne_top_iff.mpr hDf)).trans_le' H).ne
  let S := maximalSeparatedSet r A
  have hSF : S.Finite := Set.encard_ne_top_iff.mp
    ((encard_maximalSeparatedSet hpack).trans_ne hpack)
  let C := hSF.toFinset
  have hCS : (C : Set V) = S := Set.Finite.coe_toFinset _
  have hSep : IsSeparated (r:ℝ≥0∞) S := isSeparated_maximalSeparatedSet
  have hSub : S⊆A := maximalSeparatedSet_subset
  refine ⟨C,?_,?_⟩
  · have H : IsCover r A S := isCover_maximalSeparatedSet hpack
    rw [isCover_iff_subset_iUnion_closedBall,← hCS] at H
    exact H
  let ρ := (r:ℝ)/2
  have hrR : 0 < (r:ℝ) := by exact_mod_cast hr
  have hρ : 0 < ρ := half_pos hrR
  have hpair : Set.PairwiseDisjoint (C : Set V) (fun y => ball y ρ) := by
    intro x hx y hy hxy
    rw [hCS] at hx hy
    have hlt : (r:ℝ) < dist x y := by
      have he := hSep hx hy hxy
      change (r:ℝ≥0∞) < edist x y at he
      rw [edist_dist,← ENNReal.ofReal_coe_nnreal] at he
      exact (ENNReal.ofReal_lt_ofReal_iff (dist_pos.mpr hxy)).mp he
    apply Set.disjoint_left.mpr
    intro q hqx hqy
    have hd := dist_triangle_left x y q
    exact not_lt_of_ge (show dist x y ≤ (r:ℝ) from
      hd.trans (by have h₁ := mem_ball.mp hqx; have h₂ := mem_ball.mp hqy; dsimp [ρ] at *; linarith)) hlt
  have hContain : (⋃ y ∈ C, ball y ρ) ⊆ ball z (R+ρ) := by
    intro x
    simp only [mem_iUnion]
    rintro ⟨y,hy,hyx⟩
    have hy' : y ∈ S := hCS ▸ hy
    have hY := mem_closedBall.mp (hSub hy')
    exact mem_ball.mpr ((dist_triangle x y z).trans_lt (add_lt_add_of_lt_of_le (mem_ball.mp hyx) hY
      |>.trans_eq (add_comm ρ R)))
  have hvol := measure_mono (μ:= (volume : Measure V)) hContain
  rw [measure_biUnion_finset hpair (fun _ _ => isOpen_ball.measurableSet)] at hvol
  have hRatio : 0 < (R+ρ)/ρ := div_pos (by positivity) hρ
  have hBig : R+ρ = ((R+ρ)/ρ)*ρ := by field_simp
  rw [hBig,Measure.addHaar_ball_mul_of_pos volume z hRatio] at hvol
  simp only [Measure.addHaar_ball_center volume _ ρ,Finset.sum_const,nsmul_eq_mul] at hvol
  have hOut := (ENNReal.mul_le_mul_iff_left
    (measure_ball_pos (volume : Measure V) (0:V) hρ).ne' measure_ball_lt_top.ne).mp hvol
  have hEq : (R+ρ)/ρ = 1+2*R/r := by dsimp [ρ]; field_simp; ring
  simpa only [hEq] using hOut

theorem measure_closedBall_enlarge (μ : Measure V) (z : V)
    (R : ℝ) (hR : 0≤R) (r : ℝ≥0) (hr : 0<r) (A : ℝ≥0∞)
    (h : ∀ y, μ (closedBall y r) ≤ A) :
    μ (closedBall z R) ≤ ENNReal.ofReal ((1+2*R/r)^Module.finrank ℝ V)*A := by
  obtain ⟨C,hC,hcard⟩ := finite_ball_cover z R hR r hr
  calc
    _ ≤ μ (⋃ y ∈ C, closedBall y r) := measure_mono hC
    _ ≤ ∑ y ∈ C, μ (closedBall y r) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _ ∈ C, A := Finset.sum_le_sum fun y _ => h y
    _ = (C.card:ℝ≥0∞)*A := by simp
    _ ≤ _ := mul_le_mul_left hcard _

end ConditionalPowers.BallCover
