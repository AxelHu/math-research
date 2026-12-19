import ConditionalPowers.OriginalStarUniformTube
import ConditionalPowers.OriginalPinBandPull
import ConditionalPowers.OriginalPinMatrixNorm
import Mathlib.Tactic
noncomputable section
open Set Metric Function MeasureTheory
open scoped ENNReal
namespace ConditionalPowers.OriginalPinCompactBand
open OriginalStarMotion OriginalStarRows BandDeletion LocalizedTail FixedKernelFrame
variable {F U Z X:Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [MeasurableSpace U] [BorelSpace U]
    [TopologicalSpace Z] [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
local instance cF:CompleteSpace F:=FiniteDimensional.complete ℝ F
local instance cK {s:ℕ} (P:F→L[ℝ]V s):CompleteSpace P.ker:=P.isClosed_ker.isComplete.completeSpace_coe
/-- The transverse coefficient and matrix norm bound precede the choice
of actual stopped word, pin, centre, frequency and scale. The band
bound is passed through the true unnormalised fresh law of this word. -/
theorem patch {s:ℕ} [MeasurableSpace (F→L[ℝ]V s)] [BorelSpace (F→L[ℝ]V s)]
    (K:Set Z) (compact:IsCompact K) (Ω:Set (V s)) (co:IsCompact Ω) (hn:∀ θ∈Ω,θ≠0)
    (P₀:Z→F→L[ℝ]V s) (D₀:Z→U→L[ℝ](F→L[ℝ]V s)) (C:Z→F≃L[ℝ]F)
    (hp:ContinuousOn P₀ K) (hd:ContinuousOn D₀ K) (hc:ContinuousOn (fun z=>(C z).toContinuousLinearMap) K)
    (sur:∀ z∈K,Surjective (P₀ z)) (mot:∀ z∈K,∀ i:Fin s,∃ v:U,row (D₀ z v) i∉(P₀ z).toLinearMap.dualMap.range ∧ ∀ j:Fin s,j≠i → row (D₀ z v) j=0)
    (μ:Measure U) (hμ:μ univ≤1) (S α A R L:ℝ) (hα:0≤α) (hA:0<A) (hR:0<R) (hL:0≤L)
    (slab:∀ (T:U→L[ℝ]ℝ),‖T‖=1 → ∀ c r:ℝ,0<r → r≤1 → μ {x| |T x-c|≤r}≤ENNReal.ofReal (S*r^α)):
    ∃ (Γ:ℝ≥0∞) (T:ℝ),Γ<∞ ∧ 0≤T ∧ ∀ z∈K, ∀ (M:ℝ),1≤M → ∀ (B:U≃L[ℝ]U),‖B.symm.toContinuousLinearMap‖≤A →
    ∀ x₀ a:U,(∀ᵐ x ∂μ,‖B (x-x₀)‖<R) → ∀ (P:U→F→L[ℝ]V s) (dP:U→U→L[ℝ](F→L[ℝ]V s)),Measurable P →
    P a=P₀ z → dP a=D₀ z → (∀ x∈ball a (M⁻¹*R),HasFDerivAt P (dP x) x) →
    (∀ x∈ball a (M⁻¹*R),‖dP x-dP a‖≤L*‖x-a‖) →
    ∀ (τ:Measure U),τ≤μ → ∀ (ξ:Measure X) [SFinite ξ] (emb:X→L[ℝ]F) (φ:V s→ℂ),Measurable φ → ∀ H:ℝ≥0∞,
    let Q:=(P₀ z).comp (C z).toContinuousLinearMap
    (∀ (σ:Measure (F→L[ℝ]V s)) [IsFiniteMeasure σ],σ univ≤1 → (∀ᵐ W ∂σ,‖W‖≤T) →
      (∃ Tr:F→L[ℝ]Coord F (V s),(∀ x,‖Tr x‖=‖Q.ker.orthogonalProjection x‖) ∧
        ∀ θ∈Ω,∀ y,σ.map (fun W=>Tr (W.adjoint θ)) (closedBall y M⁻¹)≤Γ*ENNReal.ofReal (M^(-α))) →
      (∫⁻ W,bandNorm φ (ξ.map ((Q+M⁻¹ • W) ∘ emb)) ∂σ)≤H) →
    (∫⁻ x,bandNorm φ (ξ.map (((P (a+M⁻¹ • B (x-x₀))).comp (C z).toContinuousLinearMap) ∘ emb)) ∂τ)≤H:=by
  obtain ⟨Γ,fin,cap⟩:=OriginalStarUniformTube.cap (K×ˢΩ) (compact.prod co)
    (P₀ ∘ Prod.fst) (D₀ ∘ Prod.fst) (C ∘ Prod.fst) Prod.snd
    (hp.comp continuousOn_fst fun _ h=>h.1) (hd.comp continuousOn_fst fun _ h=>h.1)
    (hc.comp continuousOn_fst fun _ h=>h.1) continuousOn_snd (fun _ h=>sur _ h.1) (fun _ h=>hn _ h.2) (fun _ h=>mot _ h.1)
    S α A R L hα hA hR hL
  letI : NormedAddCommGroup (F→L[ℝ]V s):=ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedSpace ℝ (F→L[ℝ]V s):=ContinuousLinearMap.toNormedSpace
  letI : NormedAddCommGroup (U→L[ℝ](F→L[ℝ]V s)):=ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedAddCommGroup (F→L[ℝ]F):=ContinuousLinearMap.toNormedAddCommGroup
  obtain ⟨D,dpos,dbd⟩:=(compact.image_of_continuousOn hd).isBounded.exists_pos_norm_le
  obtain ⟨E,epos,ebd⟩:=(compact.image_of_continuousOn hc).isBounded.exists_pos_norm_le
  refine ⟨Γ,(D+L*R)*R*E,fin,by positivity,?_⟩
  intro z hz M hm B ib x₀ a support P dP mP Pz Dz diff lip τ le ξ _ emb φ mf H Q gain
  let read':=fun x:U=>a+M⁻¹ • B (x-x₀)
  have c:Continuous read':=continuous_const.add (continuous_const.smul (B.continuous.comp (continuous_id.sub continuous_const)))
  let ob:=fun x:U=>(P (read' x)).comp (C z).toContinuousLinearMap
  have post:Continuous (fun f:F→L[ℝ]V s=>f.comp (C z).toContinuousLinearMap):=continuous_id.clm_comp continuous_const
  have mob:Measurable ob:=post.measurable.comp (mP.comp c.measurable)
  have onto:Surjective Q:=(sur z hz).comp (C z).surjective
  let W:=fun x:U=>M • ((P (read' x)-P a).comp (C z).toContinuousLinearMap)
  have eq x:M • (ob x-Q)=W x:=by change M • ((P (read' x)).comp _-(P₀ z).comp _)=_;rw [←Pz,←ContinuousLinearMap.sub_comp]
  apply OriginalPinBandPull.word ξ μ τ le hμ φ mf emb Q onto ob mob M (zero_lt_one.trans_le hm) ((D+L*R)*R*E) (Γ*ENNReal.ofReal (M^(-α))) H Ω
  · filter_upwards [le.absolutelyContinuous.ae_le support] with x hx
    rw [eq]
    exact (OriginalPinMatrixNorm.bound P dP a (B (x-x₀)) (C z).toContinuousLinearMap M R D L hm hR hL hx (by rw [Dz];exact dbd _ ⟨z,hz,rfl⟩) diff lip).trans (mul_le_mul_of_nonneg_left (ebd _ ⟨z,hz,rfl⟩) (by positivity))
  · intro θ hθ y;simp_rw [eq]
    have h:=cap (z,θ) ⟨hz,hθ⟩ M (zero_lt_one.trans_le hm) μ hμ slab B ib x₀ a support P dP Pz Dz diff lip y
    dsimp only [Function.comp_apply,Prod.fst,Prod.snd] at h
    let test:=fun q:F→L[ℝ]V s=> μ {x|dist (q.ker.subtypeL (q.ker.orthogonalProjection ((W x).adjoint θ))) y≤M⁻¹}≤Γ*ENNReal.ofReal (M^(-α))
    have ht:test ((P a).comp (C z).toContinuousLinearMap):=h
    exact (congrArg test (congrArg (fun A:F→L[ℝ]V s=>A.comp (C z).toContinuousLinearMap) Pz)).mp ht
  · exact gain
#print axioms patch
end ConditionalPowers.OriginalPinCompactBand
