import Mathlib.Topology.MetricSpace.CoveringNumbers
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Analysis.SpecificLimits.Basic

/-! Any compact set has sufficiently many separated points at every
small scale below its Hausdorff dimension. Use actual covers rather
than assuming agreement with lower box dimension. -/
noncomputable section
namespace MultiplicativeConvolutions.SeparatedHausdorffNets
open Filter Set Topology Metric MeasureTheory.Measure
open scoped ENNReal NNReal

variable {X : Type*} [EMetricSpace X]

set_option maxHeartbeats 500000

theorem exists_compact_separated_net (E : Set X) (hE : IsCompact E)
    (r : ℝ≥0) (hr : 0<r) :
    ∃ A ⊆ E,A.Finite ∧ Metric.IsSeparated (r:ℝ≥0∞) A ∧ Metric.IsCover r E A := by
  obtain ⟨B,_,hB,hCover⟩ := Metric.exists_finite_isCover_of_isCompact
    (show r/2≠0 by positivity) hE
  have hp := Metric.packingNumber_two_mul_le_externalCoveringNumber (r/2) E
  have hr₂ : 2*(r/2)=r := by ring
  rw [hr₂] at hp
  have hp' : Metric.packingNumber r E≠⊤ :=
    ne_top_of_le_ne_top hB.encard_lt_top.ne (hp.trans hCover.externalCoveringNumber_le_encard)
  obtain ⟨A,hA,hFin,hS,hN⟩ := Metric.exists_set_encard_eq_packingNumber hp'
  let C := Metric.maximalSeparatedSet r E
  have hC : C.Finite := Set.encard_ne_top_iff.mp ((Metric.encard_maximalSeparatedSet hp').trans_ne hp')
  exact ⟨C,Metric.maximalSeparatedSet_subset,hC,Metric.isSeparated_maximalSeparatedSet,
    Metric.isCover_maximalSeparatedSet hp'⟩

theorem abundant_compact_separated_nets [MeasurableSpace X] [BorelSpace X] (E : Set X) (hE : IsCompact E)
    (s : ℝ≥0) (hs : (s:ℝ≥0∞)<dimH E) :
    ∃ δ>0,∀ r : ℝ≥0, 0<r → r<δ →
      ∃ A ⊆ E,A.Finite ∧ Metric.IsSeparated (r:ℝ≥0∞) A ∧
        Metric.IsCover r E A ∧ 1≤(A.ncard:ℝ≥0∞)*(2*(r:ℝ≥0∞))^(s:ℝ) := by
  classical
  by_contra! H
  let e (n : ℕ) : ℝ≥0 := 1/((n:ℝ≥0)+1)
  have he (n : ℕ) : 0<e n := by dsimp [e]; positivity
  choose r hr hru hbad using fun n : ℕ=>H (e n) (he n)
  choose A hA hF hS hN using fun n : ℕ=>exists_compact_separated_net E hE (r n) (hr n)
  letI (n : ℕ) : Fintype (A n) := (hF n).fintype
  have hE0 : Tendsto e atTop (𝓝 0) := by
    apply NNReal.tendsto_coe.mp
    simpa only [e,NNReal.coe_div,NNReal.coe_natCast,NNReal.coe_add,NNReal.coe_one] using
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hR0' : Tendsto r atTop (𝓝 0) := tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds hE0 (fun _=>zero_le _) (fun n=>(hru n).le)
  have hR0 : Tendsto (fun n=>(r n:ℝ≥0∞)) atTop (𝓝 0) := by
    simpa only [ENNReal.coe_zero] using ENNReal.tendsto_coe.mpr hR0'
  have hD0 : Tendsto (fun n=>2*(r n:ℝ≥0∞)) atTop (𝓝 0) := by
    have hor := (tendsto_const_nhds (x:=(2:ℝ≥0))).mul hR0'
    rw [mul_zero] at hor
    simpa only [ENNReal.coe_zero,ENNReal.coe_mul,ENNReal.coe_ofNat] using ENNReal.tendsto_coe.mpr hor
  let C (n : ℕ) (a : A n) := closedEBall (a:X) (r n)
  have hdiam : ∀ᶠ n in atTop,∀ a,ediam (C n a)≤2*(r n:ℝ≥0∞) :=
    Eventually.of_forall (fun n a=>Metric.ediam_closedEBall_le)
  have hcover : ∀ᶠ n in atTop,E⊆⋃ a,C n a := by
    refine Eventually.of_forall (fun n x hx=>?_ )
    obtain ⟨a,ha,hclose⟩ := hN n hx
    exact mem_iUnion.mpr ⟨⟨a,ha⟩,hclose⟩
  have hH := hausdorffMeasure_le_liminf_sum (s:ℝ) E _ hD0 C hdiam hcover
  have hEach (n : ℕ) : ∑ a : A n,ediam (C n a)^(s:ℝ)≤1 := by
    have hB := hbad n (A n) (hA n) (hF n) (hS n) (hN n)
    calc
      _ ≤ ∑ _ : A n,(2*(r n:ℝ≥0∞))^(s:ℝ) :=
        Finset.sum_le_sum (fun a _=>ENNReal.rpow_le_rpow Metric.ediam_closedEBall_le s.2)
      _ = (A n).ncard*(2*(r n:ℝ≥0∞))^(s:ℝ) := by
        rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
      _ ≤ 1 := hB.le
  have hL : liminf (fun n=>∑ a : A n,ediam (C n a)^(s:ℝ)) atTop≤1 := by
    refine liminf_le_of_le (hf := ⟨0,eventually_map.mpr (Eventually.of_forall (fun _=>zero_le _))⟩) ?_
    intro b hb
    obtain ⟨n,hn⟩ := hb.exists
    exact hn.trans (hEach n)
  exact (not_le_of_gt hs) (dimH_le_of_hausdorffMeasure_ne_top (ne_top_of_le_ne_top
    (by norm_num : (1:ℝ≥0∞)≠⊤) (hH.trans hL)))

end MultiplicativeConvolutions.SeparatedHausdorffNets
