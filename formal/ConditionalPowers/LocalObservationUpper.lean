import ConditionalPowers.SmallObservation
import ConditionalPowers.ActualSlopes
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic
noncomputable section
open MeasureTheory ProbabilityTheory Metric Set Filter Topology TopologicalSpace
open scoped ProbabilityTheory MeasureTheory ENNReal NNReal
namespace ConditionalPowers.LocalObservationUpper
open FibreMeasure
variable {Ω X Y : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
  [MeasurableSpace Y] [MeasurableEq Y] [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]

theorem charted {k : ℕ} {ι : Type*} [Countable ι] (μ : Measure Ω) [IsFiniteMeasure μ] (G : Ω→X) (hG : Measurable G)
    (f : X→Y) (hf : Measurable f) (e : Y ≃ᵐ (Fin k → ℝ)) (U : ι→Set X) (hU : ∀ i,MeasurableSet (U i))
    (hfull : ∀ᵐ z ∂μ.map G,z∈⋃ i,U i) (hl : ∀ i,∃ L : ℝ≥0,LipschitzOnWith L (e ∘ f) (U i))
    {t : ℝ} (he : exactLocal (μ.map G) t)
    (hAC : ((μ.map (f ∘ G)).map e) ≪ volume) :
    ∀ᵐ y ∂μ.map (f ∘ G), ∀ᵐ z ∂(condDistrib id (f ∘ G) μ y).map G,
      ∀ b>t-k, ∀ᶠ r : ℝ in 𝓝[>] 0, localSlope ((condDistrib id (f ∘ G) μ y).map G) z r < b := by
  let F := f ∘ G
  let m := μ.map F
  let K := (condDistrib id F μ).map G
  have hF : Measurable F := hf.comp hG
  have hc : K ∘ₘ m=μ.map G := by
    rw [show K=(condDistrib id F μ).map G from rfl,←Measure.map_comp _ _ hG,
      condDistrib_comp_map hF.aemeasurable measurable_id.aemeasurable]
    simp
  have hcar : ∀ᵐ y ∂m, ∀ᵐ z ∂K y,f z=y := by
    filter_upwards [ConditionalKernel.ae_condDistrib_fibre μ hF] with y hy
    rw [show K y=(condDistrib id F μ y).map G from Kernel.map_apply _ hG y]
    exact (ae_map_iff hG.aemeasurable (measurableSet_eq_fun hf measurable_const)).2 hy
  have hcar' : ∀ᵐ w ∂m.map e, ∀ᵐ z ∂K (e.symm w), (e ∘ f) z=w := by
    rw [e.measurableEmbedding.ae_map_iff]
    filter_upwards [hcar] with y hy
    rw [e.symm_apply_apply]
    exact hy.mono fun z hz => congrArg e hz
  by_cases ht : (k:ℝ)≤t
  swap
  · have H : ((μ.map G).map (e ∘ f)) = m.map e := by
      rw [Measure.map_map (e.measurable.comp hf) hG,Measure.map_map e.measurable hF]
      rfl
    have hzero := SmallObservation.zero (μ.map G) (e ∘ f) (e.measurable.comp hf) U hfull hl he
      (lt_of_not_ge ht) (H ▸ hAC)
    have hz : m=0 := Measure.measure_univ_eq_zero.mp (by
      have hnull := congrArg (fun M : Measure (Fin k→ℝ)=>M univ) (H.symm.trans hzero)
      simpa [Measure.map_apply e.measurable] using hnull)
    change ∀ᵐ y ∂m, _
    rw [hz]; simp
  have h := UpperCharts.charted (μ.map G) (e ∘ f) U hU hfull hl he ht
    (m.map e) hAC (fun w=>K (e.symm w)) hcar'
    (fun A hA => (Kernel.measurable_coe K hA).comp e.symm.measurable) (by
      intro A hA
      change (∫⁻ y, ((fun a=>K a A) ∘ e.symm) y ∂m.map e) = _
      rw [lintegral_map ((Kernel.measurable_coe K hA).comp e.symm.measurable) e.measurable]
      simp only [Function.comp_apply]
      simp only [e.symm_apply_apply]
      rw [←Measure.bind_apply hA K.aemeasurable]
      exact congrArg (fun M : Measure X=>M A) hc)
  rw [e.measurableEmbedding.ae_map_iff] at h
  simpa only [e.symm_apply_apply,show ∀ y,K y=(condDistrib id F μ y).map G from Kernel.map_apply _ hG]
    using h


theorem local_upper {k : ℕ} (μ : Measure Ω) [IsFiniteMeasure μ] (G : Ω→X) (hG : Measurable G)
    (f : X→EuclideanSpace ℝ (Fin k)) (hf : Measurable f) (O : Set X) (hO : IsOpen O)
    (hOfull : ∀ᵐ z ∂μ.map G,z∈O) (hl : LocallyLipschitzOn O f)
    {t : ℝ} (he : exactLocal (μ.map G) t) (hAC : μ.map (f ∘ G) ≪ volume) :
    ∀ᵐ y ∂μ.map (f ∘ G), ∀ᵐ z ∂(condDistrib id (f ∘ G) μ y).map G,
      ∀ b>t-k, ∀ᶠ r : ℝ in 𝓝[>] 0, localSlope ((condDistrib id (f ∘ G) μ y).map G) z r < b := by
  let e := (MeasurableEquiv.toLp 2 (Fin k→ℝ)).symm
  let B := {u ∈ countableBasis X | ∃ L : ℝ≥0, LipschitzOnWith L f u}
  haveI : Countable B := ((countable_countableBasis X).mono (sep_subset _ _)).to_subtype
  have hc : ∀ᵐ z ∂μ.map G,z∈⋃ u:B,u.val := by
    filter_upwards [hOfull] with z hz
    obtain ⟨L,T,hT,hLip⟩ := hl hz
    rw [hO.nhdsWithin_eq hz] at hT
    obtain ⟨u,⟨hu,hzu⟩,hus⟩ := (isBasis_countableBasis X).nhds_hasBasis.mem_iff.mp hT
    exact mem_iUnion.mpr ⟨⟨u,hu,⟨L,hLip.mono hus⟩⟩,hzu⟩
  have hLipE : LipschitzWith 1 e := PiLp.lipschitzWith_ofLp 2 _
  apply charted μ G hG f hf e (fun u:B=>u.val)
    (fun u => ((isBasis_countableBasis X).isOpen u.property.1).measurableSet) hc
    (fun u => by obtain ⟨L,hL⟩ := u.property.2; exact ⟨_,hLipE.comp_lipschitzOnWith hL⟩) he
  have hpres : Measure.map e volume=volume := (PiLp.volume_preserving_ofLp (Fin k)).map_eq
  rw [←hpres]
  exact hAC.map e.measurable

#print axioms local_upper
end ConditionalPowers.LocalObservationUpper
