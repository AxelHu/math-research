import PeakFlat.ClockFrequencyOrbit
import PeakFlat.ClockCommonPeakHeight

/-! Move each extremizing frequency into a fixed compact annulus by
powers of the adjoint clock generator, then take one genuine nonzero
limit. Undoing the integer power recovers the original frequency. -/
noncomputable section
namespace PeakFlat.CenterClockExtremizers
open MeasureTheory Filter Topology Metric Set
open PeakFlat.ClockFrequencyOrbit PeakFlat.ClockCommonPeakHeight PeakFlat.ActualMeshRate
  PeakFlat.ActualFourierLaw PeakFlat.DiscreteClockWords
open scoped ENNReal NNReal RealInnerProductSpace
variable {G V : Type*} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

theorem select_annulus_clock {r z : ℝ} (hr : 0<r) (hr₁ : r<1) (hz : 1≤z) :
    ∃ n : ℕ,r≤r^n*z ∧ r^n*z≤1 := by
  have hconv : Tendsto (fun n : ℕ=>r^n*z) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr₁).mul_const z
  have hEx : ∃ n : ℕ,r^n*z≤1 :=
    ((hconv.eventually_lt_const (by norm_num : (0:ℝ)<1)).mono (fun n h=>h.le)).exists
  refine ⟨Nat.find hEx,?_,Nat.find_spec hEx⟩
  cases h : Nat.find hEx with
  | zero => simpa only [pow_zero,one_mul] using hr₁.le.trans hz
  | succ n =>
      have hn : n<Nat.find hEx := h ▸ Nat.lt_succ_self _
      have hp := lt_of_not_ge (Nat.find_min hEx hn)
      calc
        r = r*1 := (mul_one r).symm
        _ ≤ r*(r^n*z) := mul_le_mul_of_nonneg_left hp.le hr.le
        _ = r^(n+1)*z := by rw [pow_succ']; ring

theorem adjoint_unclock (rep : G→* (V→L[ℝ] V)) (A : G) (n : ℕ) (u : V) :
    (rep (A^(-(n:ℤ)))).adjoint ((rep (A^n)).adjoint u)=u := by
  have h : A^n*A^(-(n:ℤ))=1 := by rw [zpow_neg,zpow_natCast,mul_inv_cancel]
  calc
    _ = (rep (A^n*A^(-(n:ℤ)))).adjoint u := by
      simp only [map_mul,ContinuousLinearMap.mul_def,ContinuousLinearMap.adjoint_comp,
        ContinuousLinearMap.comp_apply]
    _ = u := by
      rw [h,map_one]
      change (ContinuousLinearMap.id ℝ V).adjoint u=u
      rw [ContinuousLinearMap.adjoint_id]
      rfl

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]

omit [CompleteSpace V] [FiniteDimensional ℝ V] [BorelSpace V] in
theorem choose_extremizing_sequence (ν : Measure V) [IsProbabilityMeasure ν] :
    ∃ ζ : ℕ→V,(∀ j,1≤‖ζ j‖) ∧ (Tendsto (fun j=>‖ζ j‖) atTop atTop) ∧
      Tendsto (fun j=>‖fourier ν (ζ j)‖) atTop (𝓝 (peakHeight ν)) := by
  choose ζ hζ using (fun j : ℕ=>near_peakHeight ν ((j:ℝ)+1) (1/((j:ℝ)+1)) (by positivity))
  have hTime : Tendsto (fun j : ℕ=>(j:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun _=>le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have hNorm := tendsto_atTop_mono (fun j=> (hζ j).1) hTime
  refine ⟨ζ,fun j=>by linarith only [(hζ j).1,Nat.cast_nonneg (α:=ℝ) j],hNorm,?_⟩
  have hLog : Tendsto ζ atTop (infinity V) := tendsto_comap_iff.mpr hNorm
  have hlow : Tendsto (fun j : ℕ=>peakHeight ν-1/((j:ℝ)+1)) atTop (𝓝 (peakHeight ν)) := by
    have hc : Tendsto (fun _ : ℕ=>peakHeight ν) atTop (𝓝 (peakHeight ν)) := tendsto_const_nhds
    simpa only [sub_zero] using hc.sub tendsto_one_div_add_atTop_nhds_zero_nat
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro q hq
    filter_upwards [hlow.eventually_const_lt hq] with j hj using hj.trans (hζ j).2
  · intro q hq
    exact hLog.eventually (norm_fourier_eventually_lt_peak ν hq)

omit [BorelSpace V] in
theorem center_extremizing_sequence (ν : Measure V) [IsProbabilityMeasure ν]
    (rep : G→* (V→L[ℝ] V)) (A : G) {r : ℝ} (hr : 0<r) (hr₁ : r<1)
    (hA : ∀ x,‖(rep A).adjoint x‖=r*‖x‖) (clk : G→ℤ) (hOne : clk 1=0) :
    ∃ (v : V) (η : ℕ→V) (N : ℕ→ℕ),
      r≤‖v‖ ∧ Tendsto η atTop (𝓝 v) ∧ Tendsto N atTop atTop ∧
      Tendsto (fun j=>‖fourier ν (omega rep A (η j) clk (N j) ⟨1,hOne⟩)‖)
        atTop (𝓝 (peakHeight ν)) := by
  obtain ⟨ζ,hζ,hNorm,hFourier⟩ := choose_extremizing_sequence ν
  choose N hN using (fun j=>select_annulus_clock hr hr₁ (hζ j))
  let η (j : ℕ) := (rep (A^(N j))).adjoint (ζ j)
  have hBounds (j : ℕ) : r≤‖η j‖ ∧ ‖η j‖≤1 := by
    simpa only [η,nat_shift_norm rep A r hA] using hN j
  have hNTop : Tendsto N atTop atTop := by
    refine tendsto_atTop.mpr (fun m=>?_ )
    have hP : 0<r^m := pow_pos hr _
    filter_upwards [hNorm.eventually (eventually_gt_atTop (1/r^m))] with j hj
    by_contra! h
    have hR : r^m≤r^(N j) := by
      rw [show m=N j+(m-N j) by omega,pow_add]
      exact mul_le_of_le_one_right (pow_nonneg hr.le _) (pow_le_one₀ hr.le hr₁.le)
    have h₁ : 1<r^m*‖ζ j‖ := by rw [mul_comm]; exact (div_lt_iff₀ hP).mp hj
    exact (not_lt_of_ge (hN j).2) (h₁.trans_le (mul_le_mul_of_nonneg_right hR (norm_nonneg _)))
  let S : Set V := closedBall 0 1 ∩ {u | r≤‖u‖}
  have hS : IsCompact S :=
    (isCompact_closedBall 0 1).inter_right (isClosed_le continuous_const continuous_norm)
  have hη : ∀ j,η j∈S := fun j=>⟨mem_closedBall_zero_iff.mpr (hBounds j).2,(hBounds j).1⟩
  obtain ⟨v,hv,φ,hφ,hLim⟩ := hS.isSeqCompact hη
  refine ⟨v,η ∘ φ,N ∘ φ,hv.2,hLim,hNTop.comp hφ.tendsto_atTop,?_⟩
  apply (hFourier.comp hφ.tendsto_atTop).congr'
  exact Eventually.of_forall (fun j=>by
    change ‖fourier ν (ζ (φ j))‖=‖fourier ν (omega rep A (η (φ j)) clk (N (φ j)) ⟨1,hOne⟩)‖
    simp only [omega,mul_one,η,adjoint_unclock])

#print axioms center_extremizing_sequence
end PeakFlat.CenterClockExtremizers
