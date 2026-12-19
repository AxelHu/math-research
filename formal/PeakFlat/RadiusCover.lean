import PeakFlat.ActualSpectrumPackingLower
import Mathlib.Topology.MetricSpace.CoveringNumbers

/-! At fixed positive radius, the minimum number of balls is bounded
below by the real volume divided by the volume of one ball. In the
other direction, it is bounded above using the disjoint smaller
balls of a maximal separated subset. -/
noncomputable section
namespace PeakFlat.RadiusCover
open MeasureTheory Measure Metric Set Module
open scoped ENNReal NNReal
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]

omit [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
theorem packing_finite_of_bounded {S : Set V} (hS : Bornology.IsBounded S) {a : ℝ≥0} (ha : 0<a) :
    packingNumber a S ≠ ⊤ := by
  obtain ⟨C,_hCS,hFin,hCover⟩ := Metric.exists_finite_isCover_of_isCompact_closure
    (show a/2≠0 from (by positivity : 0<a/2).ne') hS.isCompact_closure
  have hBound := (packingNumber_two_mul_le_externalCoveringNumber (a/2) S).trans
    hCover.externalCoveringNumber_le_encard
  rw [show (2*(a/2):ℝ≥0)=a by ring] at hBound
  exact (hBound.trans_lt (encard_lt_top_iff.mpr hFin)).ne

def unitCoverCount (S : Set V) : ℕ :=
  (coveringNumber 1 S).toNat

private theorem ballsVolumeFinset (C : Finset V) (r : ℝ)
    (hDisj : (C : Set V).PairwiseDisjoint (fun x=>ball x r)) :
    volume.real (⋃ x∈C,ball x r) = (C.card:ℝ)*volume.real (ball (0:V) r) := by
  unfold Measure.real
  rw [measure_biUnion_finset hDisj (fun _ _=>isOpen_ball.measurableSet)]
  have H (x : V) : volume (ball x r)=volume (ball (0:V) r) := by
    rw [InnerProductSpace.volume_ball,InnerProductSpace.volume_ball]
  simp_rw [H]
  rw [Finset.sum_const,nsmul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_natCast]

theorem realVolume_le_unitCover {S : Set V} (hS : Bornology.IsBounded S) :
    volume.real S ≤ (unitCoverCount S:ℝ)*volume.real (closedBall (0:V) 1) := by
  have hN : coveringNumber 1 S ≠ ⊤ :=
    ((coveringNumber_le_packingNumber 1 S).trans_lt (packing_finite_of_bounded hS zero_lt_one).lt_top).ne
  obtain ⟨C,_hCS,hFin,hCover,hCard⟩ := exists_set_encard_eq_coveringNumber hN
  let F := hFin.toFinset
  have hCF : (F:Set V)=C := hFin.coe_toFinset
  have hCount : F.card=unitCoverCount S := by
    rw [unitCoverCount,←hCard,←hCF,Set.encard_coe_eq_coe_finsetCard,ENat.toNat_coe]
  have hSub : S⊆⋃ x∈F,closedBall x 1 := by
    intro x hx
    obtain ⟨y,hy,hxy⟩ := hCover hx
    refine Set.mem_iUnion₂.mpr ⟨y,by rwa [←Finset.mem_coe,hCF],?_⟩
    exact Metric.mem_closedBall.mpr (by exact_mod_cast hxy)
  have hBall (y : V) : volume (closedBall y 1)<⊤ :=
    (isCompact_closedBall y 1).measure_lt_top
  have hLe : volume S ≤ (F.card:ℝ≥0∞)*volume (closedBall (0:V) 1) := calc
    _ ≤ volume (⋃ x∈F,closedBall x 1) := measure_mono hSub
    _ ≤ ∑ x∈F,volume (closedBall x 1) := measure_biUnion_finset_le _ _
    _ = _ := by
      have H (x : V) : volume (closedBall x 1)=volume (closedBall (0:V) 1) := by
        rw [addHaar_closedBall_eq_addHaar_ball,addHaar_closedBall_eq_addHaar_ball,
          InnerProductSpace.volume_ball,InnerProductSpace.volume_ball]
      simp_rw [H]
      rw [Finset.sum_const,nsmul_eq_mul]
  have hp : (F.card:ℝ≥0∞)*volume (closedBall (0:V) 1) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (hBall 0).ne
  have hRes := ENNReal.toReal_mono hp hLe
  rw [ENNReal.toReal_mul,ENNReal.toReal_natCast,hCount] at hRes
  exact hRes

theorem unitCover_le_volume_of_thickening {S U : Set V} (hS : Bornology.IsBounded S)
    (hU : volume U≠⊤) {r : ℝ} (hr : r≤1/2) (hBall : ∀ x∈S,ball x r⊆U) :
    (unitCoverCount S:ℝ)*volume.real (ball (0:V) r)≤volume.real U := by
  have hN := packing_finite_of_bounded hS (show (0:ℝ≥0)<1 from zero_lt_one)
  obtain ⟨C,hCS,hFin,hSep,hCard⟩ := exists_set_encard_eq_packingNumber hN
  let F := hFin.toFinset
  have hCF : (F:Set V)=C := hFin.coe_toFinset
  have hCount : unitCoverCount S≤F.card := by
    have H := coveringNumber_le_packingNumber 1 S
    rw [←hCard,←hCF,Set.encard_coe_eq_coe_finsetCard] at H
    simpa [unitCoverCount] using ENat.toNat_le_toNat H (by simp)
  have hDisj : (F:Set V).PairwiseDisjoint (fun x=>ball x r) := by
    intro x hx y hy hxy
    have hs := hSep (hCF ▸ hx) (hCF ▸ hy) hxy
    have hD : 1<dist x y := by
      change (1:ℝ≥0∞)<edist x y at hs
      rw [edist_dist,←ENNReal.ofReal_one,ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by norm_num : (0:ℝ)≤1)] at hs
      exact hs
    refine Set.disjoint_left.mpr (fun z hzx hzy=>?_ )
    have hLower := dist_triangle x z y
    rw [dist_comm x z] at hLower
    linarith only [hLower,Metric.mem_ball.mp hzx,Metric.mem_ball.mp hzy,hr,hD]
  have hSub : (⋃ x∈F,ball x r)⊆U := by
    intro x hx
    obtain ⟨y,hy,hyx⟩ := Set.mem_iUnion₂.mp hx
    exact hBall y (hCS (hCF ▸ hy)) hyx
  calc
    _ ≤ (F.card:ℝ)*volume.real (ball (0:V) r) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hCount) ENNReal.toReal_nonneg
    _ = volume.real (⋃ x∈F,ball x r) := (ballsVolumeFinset F r hDisj).symm
    _ ≤ _ := measureReal_mono hSub hU

#print axioms realVolume_le_unitCover
#print axioms unitCover_le_volume_of_thickening
end PeakFlat.RadiusCover
