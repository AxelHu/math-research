import ConditionalPowers.OriginalWindowAverage
import ConditionalPowers.BandFiniteMixture
import ConditionalPowers.PhysicalBandDensity
import Mathlib.Tactic
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace ConditionalPowers.OriginalWordCost
open LocalizedTail BandDeletion PhysicalBandDensity SchwartzLowPass
variable {U X Z V W:Type*} [MeasurableSpace U] [MeasurableSpace X] [MeasurableSpace Z]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W]
/-- A common frequency-independent L¹ bound on the literal transfer
kernel. It never requires cancellation from the lost parameter mass. -/
theorem kernel (φ:SchwartzMap V ℝ):∃ C:ℝ≥0∞,C<∞ ∧ ∀ a:ℝ,0<a →
    Measurable (delta φ a) ∧ (∫⁻ x,‖delta φ a x‖ₑ)≤C:=by
  let g:=fun x:V=>(φ x:ℂ)
  have hg:Measurable g:=Complex.continuous_ofReal.measurable.comp φ.continuous.measurable
  have gi:Integrable g volume:=Complex.ofRealCLM.integrable_comp (φ.integrable (μ:=volume))
  let B:=∫⁻ x,‖g x‖ₑ
  refine ⟨B+B,ENNReal.add_lt_top.mpr ⟨gi.hasFiniteIntegral,gi.hasFiniteIntegral⟩,?_⟩;intro a ha
  have e (x:V):delta φ a x=dilated g (2*a) x-dilated g a x:=by simp [g,delta,SchwartzLowPass.kernel,dilated]
  have m (v:ℝ):Measurable (dilated g v):=measurable_const.mul (hg.comp (measurable_const.smul measurable_id))
  refine ⟨(funext e) ▸ (m (2*a)).sub (m a),?_⟩
  calc
    _ ≤ ∫⁻ x,‖dilated g (2*a) x‖ₑ+‖dilated g a x‖ₑ:=lintegral_mono fun x=>by rw [e];exact enorm_sub_le
    _ = B+B:=by rw [lintegral_add_left ((m (2*a)).enorm),dilated_l1_eq g hg (by positivity:0<2*a),dilated_l1_eq g hg ha]
/-- Costs use the parameter-independent original source weights, not
normalized masses or cardinality. This also gives joint measurability
of the moving sum and a uniform pointwise bound at every frequency. -/
theorem words (μ:Measure Z) [IsProbabilityMeasure μ] (R:Z→W) (hR:Measurable R) (B:Set Z)
    (ξ:Measure X) [IsProbabilityMeasure ξ] (F:U×X→V) (hF:Measurable F) (g:V→ℂ) (hg:Measurable g)
    (T:W→X→X) (hT:∀ w,Measurable (T w)):
    let m:=fun w:W=>μ (R ⁻¹' {w} ∩ B)
    let b:=fun w u=>bandNorm g (ξ.map (fun z=>F (u,T w z)))
    (∑ w,m w)≤1 ∧ (∀ w,Measurable (b w)) ∧ Measurable (fun u=>∑ w,m w*b w u) ∧
      ∀ u,(∑ w,m w*b w u)≤∫⁻ x,‖g x‖ₑ:=by
  intro m b
  have hsum:(∑ w,m w)≤1:=by
    calc
      _≤∑ w,μ (R ⁻¹' {w}):=Finset.sum_le_sum fun _ _=>measure_mono inter_subset_left
      _=1:=by rw [sum_measure_preimage_singleton _ (fun w _=>hR (measurableSet_singleton w))];simp
  have hm (w:W):Measurable (b w):=BandFiniteMixture.band_norm_moving_map ξ g hg (fun z=>F (z.1,T w z.2)) (hF.comp (measurable_fst.prodMk ((hT w).comp measurable_snd)))
  refine ⟨hsum,hm,Finset.measurable_sum _ (fun w _=>measurable_const.mul (hm w)),?_⟩;intro u
  let K:=∫⁻ x,‖g x‖ₑ
  have hf (w:W):Measurable (fun z=>F (u,T w z)):=hF.comp (measurable_const.prodMk (hT w))
  calc
    _≤∑ w,m w*K:=Finset.sum_le_sum fun w _=>mul_le_mul_right ((smoothed_l1 g hg _).trans_eq (by rw [Measure.map_apply (hf w) MeasurableSet.univ,Set.preimage_univ,measure_univ,mul_one])) _
    _=(∑ w,m w)*K:=by rw [Finset.sum_mul]
    _≤1*K:=mul_le_mul_left hsum _
    _=_:=one_mul _
#print axioms kernel
#print axioms words
end ConditionalPowers.OriginalWordCost
