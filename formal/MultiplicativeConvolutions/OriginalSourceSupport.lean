import MultiplicativeConvolutions.OriginalCenteredSupport

/-! Translation to the center of coding preserves distinct support
points of the original marginal; the hypothesis applies to the
uncentered input probability exactly as in the paper. -/
noncomputable section
namespace MultiplicativeConvolutions.OriginalSourceSupport
open MeasureTheory Set Topology Metric
open MultiplicativeConvolutions.CompactSubsystemCoding
open MultiplicativeConvolutions.CodedPolynomialExclusions
open MultiplicativeConvolutions.GlobalAnalyticSublevel
open MultiplicativeConvolutions.OriginalCenteredSupport
variable {E : Set ℝ} {m : ℕ}

theorem translated_mem (S : CodingData E m) (μ : Measure (Fin m)) [IsProbabilityMeasure μ]
    {x : ℝ} (hx : x∈(rawLaw S μ).support) : x-S.center∈(centeredLaw S μ).support := by
  let f (x : ℝ) := x-S.center
  have hf : Continuous f := continuous_id.sub continuous_const
  have he : (rawLaw S μ).map f=centeredLaw S μ := by
    rw [rawLaw,Measure.map_map hf.measurable S.code_measurable];rfl
  rw [←he]
  apply (Measure.mem_support_iff_forall _).mpr
  intro U hU
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp hU
  apply lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [Measure.map_apply hf.measurable isOpen_ball.measurableSet]
  exact (Measure.mem_support_iff_forall _).mp hx _ (hf.continuousAt.preimage_mem_nhds (ball_mem_nhds _ hε))

theorem centered_infinite_of_original (S : CodingData E m) (μ : Measure (Fin m)) [IsProbabilityMeasure μ]
    (b s : Fin m→ℝ) (h : ∀ j x,(S.S j).map x=b j+s j*x)
    (hw : ∀ j,0<μ {j}) (hs : ∀ j,0 < abs (s j) ∧ abs (s j)<1)
    (hn : (rawLaw S μ).support.Nontrivial) : (centeredLaw S μ).support.Infinite := by
  obtain ⟨x,hx,y,hy,hxy⟩ := hn
  exact centered_infinite S μ b s h hw hs ⟨_,translated_mem S μ hx,_,translated_mem S μ hy,sub_left_inj.not.mpr hxy⟩
end MultiplicativeConvolutions.OriginalSourceSupport
