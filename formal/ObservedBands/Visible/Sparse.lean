import PeakFlat.Bridge

/-! The large-spectrum input for the moving row argument, including
actual unit balls and real radii. The quantitative cover exponent of
the flattening theorem already gives a covering, even when the
Fourier limsup vanishes. -/

noncomputable section
namespace Visible
open MeasureTheory Filter Metric Set Topology Real
open PeakBridge PeakFlat.CoverExponent PeakFlat.RadiusCover PeakFlat.ActualMoment
  PeakFlat.ActualFourierLaw PeakFlat.ActualMeshRate
open scoped ENNReal NNReal

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [Nontrivial V]

def Sparse (ν : Measure V) : Prop :=
  ∀ ε : ℝ, 0<ε → ∃ β : ℝ, 0<β ∧ ∀ᶠ T : ℝ in atTop,
    ∃ F : Finset V, (F.card:ℝ)≤T^ε ∧
      ∀ x : V, ‖x‖≤T → T^(-β)<‖fourier ν x‖ → ∃ y∈F, dist x y≤1

omit [Nontrivial V] in
theorem cover_vanishes {ν : Measure V} (h : SpectrumLimits ν) :
    Tendsto (upperCoverExponent ν) (𝓝[>] 0) (𝓝 0) := by
  have hd : Tendsto (fun δ : ℝ => δ*PeakFlat.Rates.loss δ) (𝓝[>] 0) (𝓝 0) := by
    simpa only [PeakFlat.Rates.loss,Pi.neg_apply,mul_neg,zero_mul,neg_zero]
      using ((Real.continuous_mul_log.tendsto 0).neg.mono_left
        (nhdsWithin_le_nhds (s:=Ioi (0:ℝ))))
  have hh := h.2.2.2.mul hd
  rw [mul_zero] at hh
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ)<1)).filter_mono nhdsWithin_le_nhds] with δ hδ hu
  exact div_mul_cancel₀ _ (PeakFlat.Rates.denominator_pos hδ hu).ne'

theorem count_tail (ν : Measure V) [IsProbabilityMeasure ν] {β ε : ℝ}
    (hb : 0<β) (h : upperCoverExponent ν β < ε) :
    ∀ᶠ T : ℝ in atTop, (unitCoverCount (actualSpectrum ν β T):ℝ) ≤ T^ε := by
  have hv := eventually_lt_of_limsup_lt h
    (isBoundedUnder_of_eventually_le (cover_logs_upper ν hb))
  filter_upwards [eventually_gt_atTop (1:ℝ),event_count_positive ν hb,hv] with T hT hN hL
  have hp := zero_lt_one.trans hT
  apply (Real.log_le_log_iff hN (Real.rpow_pos_of_pos hp ε)).mp
  rw [log_rpow hp]
  exact ((div_lt_iff₀ (Real.log_pos hT)).mp hL).le

omit [BorelSpace V] [Nontrivial V] in
theorem realize_cover (ν : Measure V) (β T : ℝ) :
    ∃ F : Finset V, F.card=unitCoverCount (actualSpectrum ν β T) ∧
      ∀ x : V, ‖x‖≤T → T^(-β)<‖fourier ν x‖ → ∃ y∈F, dist x y≤1 := by
  let S := actualSpectrum ν β T
  have hb : Bornology.IsBounded S :=
    (isBounded_closedBall : Bornology.IsBounded (closedBall (0:V) T)).subset inter_subset_left
  have hn : coveringNumber 1 S ≠ ⊤ :=
    ((coveringNumber_le_packingNumber 1 S).trans_lt (packing_finite_of_bounded hb zero_lt_one).lt_top).ne
  obtain ⟨C,_,hf,hc,he⟩ := exists_set_encard_eq_coveringNumber hn
  let F := hf.toFinset
  have hF : (F:Set V)=C := hf.coe_toFinset
  refine ⟨F,?_,?_⟩
  · change F.card=unitCoverCount S
    rw [unitCoverCount,←he,←hF,Set.encard_coe_eq_coe_finsetCard,ENat.toNat_coe]
  · intro x hx h
    obtain ⟨y,hy,hxy⟩ := hc (show x∈S from ⟨mem_closedBall_zero_iff.mpr hx,h⟩)
    exact ⟨y,by rwa [←Finset.mem_coe,hF],by exact_mod_cast hxy⟩

theorem sparse_of_limits {ν : Measure V} [IsProbabilityMeasure ν] (h : SpectrumLimits ν) :
    Sparse ν := by
  intro ε hε
  obtain ⟨β,hβ,hb⟩ := ((show ∀ᶠ x in 𝓝[>] (0:ℝ), 0<x from self_mem_nhdsWithin).and
    ((cover_vanishes h).eventually_lt_const hε)).exists
  refine ⟨β,hβ,?_⟩
  filter_upwards [count_tail ν hβ hb] with T hT
  obtain ⟨F,hF,hc⟩ := realize_cover ν β T
  exact ⟨F,by rwa [hF],hc⟩

theorem sparse_self_similar {I : Type*} [Fintype I] (ν : Measure V) [IsProbabilityMeasure ν]
    (U : I → V ≃ₗᵢ[ℝ] V) (b : I → V) (p r : I → ℝ)
    (hp : ∀ i, 0<p i) (hm : ∑ i, p i=1) (hr : ∀ i, 0<r i ∧ r i<1)
    (hν : ν=∑ i, ENNReal.ofReal (p i) • ν.map (fun x => r i • U i x+b i))
    (hSpan : affineSpan ℝ ν.support=⊤) : Sparse ν := by
  obtain ⟨⟨Q,hQ,hs⟩,h⟩ := fourier_peak_flattening ν U b p r hp hm hr hν hSpan
  exact sparse_of_limits (h Q hQ hs).spectrum

end Visible
