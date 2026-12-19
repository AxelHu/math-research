import ConditionalPowers.InvertibleFrames
import ConditionalPowers.StoppedAffineProduct
import ConditionalPowers.OriginalPinStoppedAverage
import ConditionalPowers.OriginalPinCompactBand
import ConditionalPowers.OriginalPinPhysicalNeighborhood
import ConditionalPowers.PinSlabAddress
import Mathlib.Tactic
noncomputable section
open MeasureTheory Set Function Real Metric
open scoped ENNReal FourierTransform
namespace ConditionalPowers.OriginalPinStrictPinWindow
open OrdinaryStop TransferStops BernoulliPrepend StoppedAffineProduct StoppedDoubleDeletion NormalizedWordOperator
variable {I:Type*} [Fintype I] [DecidableEq I] {A T:I→Type*}
    [∀ i,Fintype (A i)] [∀ i,MeasurableSpace (A i)] [∀ i,MeasurableSingletonClass (A i)]
    [∀ i,NormedAddCommGroup (T i)] [∀ i,NormedSpace ℝ (T i)] [∀ i,FiniteDimensional ℝ (T i)]
    [∀ i,MeasurableSpace (T i)] [∀ i,BorelSpace (T i)] [∀ i,SecondCountableTopology (T i)]
open OriginalStarMotion OriginalStarRows BandDeletion LocalizedTail RealStopGeometry
variable {Z F X:Type*} [TopologicalSpace Z] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
set_option maxHeartbeats 900000 in
/-- A strictly admissible core is enough: compute the true pin-law exponent and coarse compact motion constants first, then choose one open band neighborhood of the core. Good rectangles may be shrunk only after seeing it. -/
theorem windows {s:ℕ} [MeasurableSpace (F→L[ℝ]V s)] [BorelSpace (F→L[ℝ]V s)]
    (p:∀ i,Measure (A i)) [∀ i,IsProbabilityMeasure (p i)] (pos:∀ i a,0<p i {a})
    (L:∀ i,A i→T i→L[ℝ]T i) (b:∀ i,A i→T i) (code:∀ i,(ℕ→A i)→T i) (mc:∀ i,Measurable (code i))
    (rec:∀ i x,code i x=b i (x 0)+L i (x 0) (code i (fun j=>x (j+1))))
    (d:∀ i,A i→ℝ) {m D:ℝ} (hm:0<m) (hd:∀ i a,m≤d i a) (hD:0≤D) (hmax:∀ i a,d i a≤D) (pad:∀ i,A i)
    (hL:∀ i a x,‖L i a x‖=exp (-d i a)*‖x‖) {R:ℝ} (hR:0≤R) (rad:∀ x,‖RealStopGeometry.eval code x‖≤R)
    (full:∀ A':(∀ i,T i)→L[ℝ]ℝ,‖A'‖=1 → ∃ x y,A' (RealStopGeometry.eval code x)≠A' (RealStopGeometry.eval code y))
    (K:Set Z) (comp:IsCompact K) (Ω:Set (V s)) (co:IsCompact Ω) (hn:∀ θ∈Ω,θ≠0)
    (P₀:Z→F→L[ℝ]V s) (D₀:Z→(∀ i,T i)→L[ℝ](F→L[ℝ]V s)) (C:Z→F≃L[ℝ]F)
    (hp:ContinuousOn P₀ K) (hder:ContinuousOn D₀ K) (hc:ContinuousOn (fun z=>(C z).toContinuousLinearMap) K)
    (sur:∀ z∈K,Surjective (P₀ z)) (mot:∀ z∈K,∀ i:Fin s,∃ v:(∀ i,T i),row (D₀ z v) i∉(P₀ z).toLinearMap.dualMap.range ∧ ∀ j:Fin s,j≠i → row (D₀ z v) j=0)
    (ξ:Measure X) [SFinite ξ] (emb:X→L[ℝ]F) (g:SchwartzMap (V s) ℂ)
    (core:Set (F→L[ℝ]V s)) (gain:OriginalPinPhysicalNeighborhood.Around ξ emb g Ω core)
    (K':ℝ) (hK':0≤K'):
    let ν:=(addressLaw p).map (RealStopGeometry.eval code)
    ∃ c:ℝ,0<c ∧ ∃ H:ℝ≥0∞,H<∞ ∧ ∃ O:Set (F→L[ℝ]V s),IsOpen O ∧ core⊆O ∧ ∀ (U:Set (∀ i,T i)),MeasurableSet U →
    ∀ r:ℝ,0<r → ∀ (P:(∀ i,T i)→F→L[ℝ]V s) (dP:(∀ i,T i)→(∀ i,T i)→L[ℝ](F→L[ℝ]V s)) (C':F≃L[ℝ]F),
    Measurable P → (∀ a∈U,∃ z∈K,P a=P₀ z ∧ dP a=D₀ z ∧ C'=C z ∧ (P₀ z).comp (C z).toContinuousLinearMap∈O) →
    (∀ a∈U,∀ y∈ball a r,HasFDerivAt P (dP y) y) → (∀ a∈U,∀ y∈ball a r,‖dP y-dP a‖≤K'*‖y-a‖) →
    ∀ M:ℝ,1≤M → M⁻¹*(2*R+1)≤r →
    (∫⁻ a,bandNorm (dilated (𝓕⁻ (g:V s→ℂ)) (M^2)) (ξ.map (((P a).comp C'.toContinuousLinearMap) ∘ emb)) ∂ν.restrict U)≤H*ENNReal.ofReal (M^(-c)):=by
  classical
  intro ν
  obtain ⟨S,α,_,hα,slab⟩:=PinSlab.unrestricted p pos L b code mc rec d hm hd hD hmax pad hL rad full
  have mev:Measurable (RealStopGeometry.eval code):=measurable_pi_lambda _ fun i=>(mc i).comp (measurable_pi_apply i)
  haveI:IsProbabilityMeasure ν:=Measure.isProbabilityMeasure_map mev.aemeasurable
  have Rp:0<2*R+1:=by linarith
  obtain ⟨Γ,T',fin,tpos,patch⟩:=OriginalPinCompactBand.patch (X:=X) K comp Ω co hn P₀ D₀ C hp hder hc sur mot ν (by simp) S α (exp D) (2*R+1) K' hα.le (exp_pos _) Rp hK' (fun P h c r hr _=>slab P h c r hr)
  obtain ⟨c,hc',H,finH,O,openO,inside,phys⟩:=gain α hα Γ fin T' tpos
  refine ⟨c,hc',H,finH,O,openO,inside,?_⟩
  intro U mU r _ P dP C' mP match' diff lip M big small
  let N:=fun _:I=>⌈log M/m⌉₊
  let hN:=PhysicalSimilarityCriterion.horizon hm d hd (log M)
  let φ:=dilated (𝓕⁻ (g:V s→ℂ)) (M^2)
  have mf:Measurable φ:=by dsimp only [φ];rw [←SchwartzMap.fourierInv_coe];exact measurable_const.mul ((𝓕⁻ g:SchwartzMap (V s) ℂ).continuous.measurable.comp (measurable_const.smul measurable_id))
  let cost:=fun a:(∀ i,T i)=>bandNorm φ (ξ.map (((P a).comp C'.toContinuousLinearMap) ∘ emb))
  have mcost:Measurable cost:=by
    let f:=fun z:((∀ i,T i)×X)=>(P z.1) (C' (emb z.2))
    have app:Continuous (fun w:(F→L[ℝ]V s)×F=>w.1 w.2):=continuous_fst.clm_apply continuous_snd
    have meas:Measurable f:=app.measurable.comp ((mP.comp measurable_fst).prodMk ((C'.continuous.comp emb.continuous).measurable.comp measurable_snd))
    exact BandFiniteMixture.band_norm_moving_map ξ φ mf f meas
  apply OriginalPinStoppedAverage.average p L b code mc rec d hL pad hD hmax rad U mU M big N hN cost mcost
  intro x₀ a _ ha B _ ib support read'
  obtain ⟨z,hz,Pa,Da,Cz,inO⟩:=match' a ha
  subst C'
  exact patch z hz M big B ib x₀ a support P dP mP Pa Da
    (fun y hy=>diff a ha y (ball_subset_ball small hy)) (fun y hy=>lip a ha y (ball_subset_ball small hy))
    (ν.restrict (read' ⁻¹' U)) Measure.restrict_le_self ξ emb φ mf _ (phys _ inO M big)
#print axioms windows
end ConditionalPowers.OriginalPinStrictPinWindow
