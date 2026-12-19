import ConditionalPowers.OriginalPhysicalGain
import ConditionalPowers.RawBoundedMatrixChart
import ConditionalPowers.RawTransverseChart
import Mathlib.Tactic
noncomputable section
set_option maxHeartbeats 950000
open MeasureTheory Set Metric
open scoped ENNReal FourierTransform
namespace ConditionalPowers.OriginalRawPhysicalBand
open OrdinaryStop TransferStops BernoulliPrepend StoppedAffineProduct StoppedActiveCells StoppedCellWeights
  StoppedFloorCells StoppedDoubleDeletion BandDeletion LocalizedTail UnitAddTorus TorusChart TorusCell
  PowerExpansion DyadicEnergy GeometricMixtureDecay FixedKernelFrame TransverseParameterChart
variable {I : Type*} [Fintype I] [DecidableEq I] {Letters : I→Type*}
  [∀ i,Fintype (Letters i)] [∀ i,MeasurableSpace (Letters i)] [∀ i,MeasurableSingletonClass (Letters i)]
  {T : I→Type*} [∀ i,NormedAddCommGroup (T i)] [∀ i,NormedSpace ℝ (T i)]
  [∀ i,FiniteDimensional ℝ (T i)] [∀ i,MeasurableSpace (T i)] [∀ i,BorelSpace (T i)] [∀ i,SecondCountableTopology (T i)]
  {F : Type*}
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
abbrev Target (k : ℕ) := EuclideanSpace ℝ (Fin k)

local instance kernelComplete {k:ℕ} (P:F→L[ℝ]Target k) : CompleteSpace P.ker := by
  letI : CompleteSpace F:=FiniteDimensional.complete ℝ F
  exact P.isClosed_ker.isComplete.completeSpace_coe

open Real PhysicalJointRows
open RawBoundedMatrixChart
/-- Original physical gain for an arbitrary subprobability on the
actual bounded operator-norm ball of matrices, with no basis,
enumeration, period lattice, scale chart, or pre-furnished gain. -/
theorem raw {k : ℕ} (hk:0<k) (p : ∀ i,Measure (Letters i)) [∀ i,IsProbabilityMeasure (p i)]
    (L : ∀ i,Letters i→T i→L[ℝ] T i) (b' : ∀ i,Letters i→T i)
    (code : ∀ i,(ℕ→Letters i)→T i) (hE : ∀ i,Measurable (code i))
    (rec : ∀ i x,code i x=b' i (x 0)+L i (x 0) (code i (fun j=>x (j+1))))
    (d : ∀ i,Letters i→ℝ) (hL : ∀ i a x,‖L i a x‖=Real.exp (-d i a)*‖x‖)
    {bmin B:ℝ} (hmin:0<bmin) (hd:∀ i a,bmin≤d i a) (hB:0≤B) (hmax:∀ i a,d i a≤B)
    (pad : ∀ i,Letters i) (R₀ : ℝ) (hR₀ : 0≤R₀) (hr : ∀ a:Addr Letters,‖fun i=>code i (a i)‖≤R₀)
    (emb : (∀ i,T i)→L[ℝ] F)
    (R : ℝ) (hR : 0≤R)
    (g : SchwartzMap (Target k) ℂ) (hg : HasCompactSupport (g : Target k→ℂ))
    (Ω : Set (Target k)) (hΩ : MeasurableSet Ω) (hΩR : Ω⊆closedBall 0 R) (hgΩ : ∀ z,z∉Ω → g z=0)
    (D : Set (F→L[ℝ] Target k)) (hD : IsCompact D) (hOnto : ∀ P∈D,Function.Surjective P)
    [MeasurableSpace (F→L[ℝ]Target k)] [BorelSpace (F→L[ℝ]Target k)]
    (Rσ : ℝ) (hRσ : 0≤Rσ)
    (hdim:k<Module.finrank ℝ F) (A_tube:ℝ≥0∞) (hAp:A_tube<∞) (α:ℝ) (hα:0<α)
    (dim:((∀ i,T i)→L[ℝ](Fin k→ℝ))→ℝ) (joint:((∀ i,T i)→L[ℝ](Option (Fin k)→ℝ))→ℝ)
    (hsc:LowerSemicontinuous fun P:F→L[ℝ]Target k=>dim ((EuclideanTailCap.supMap k).comp (P.comp emb)))
    (hscJ:LowerSemicontinuous fun z:(F→L[ℝ]Target k)×Metric.sphere (0:F) 1=>
      joint ((join ((EuclideanTailCap.supMap k).comp z.1) (innerSL ℝ z.2.val)).comp emb))
    (hFull:∀ P∈D,dim ((EuclideanTailCap.supMap k).comp (P.comp emb))=k)
    (hStrict:∀ P∈D,∀ v:F,‖v‖=1 → P v=0 → (k:ℝ)<joint ((join ((EuclideanTailCap.supMap k).comp P) (innerSL ℝ v)).comp emb))
    (hinv:∀ P G,G∈closure (NormalizedWordOperator.frames L d pad) → dim (P.comp G)=dim P)
    (hinvJ:∀ P G,G∈closure (NormalizedWordOperator.frames L d pad) → joint (P.comp G)=joint P) :
    let μ:=addressLaw p
    let ξ:=μ.map (fun a:Addr Letters=>fun i=>code i (a i))
    DimensionSourceCap.UniformGridInput ξ dim → DimensionSourceCap.UniformGridInput ξ joint →
    ∃ c:ℝ,0<c ∧ ∃ H:ℝ≥0∞,H<∞ ∧ ∃ O:Set (F→L[ℝ]Target k),IsOpen O ∧ D⊆O ∧ ∀ P∈O,
      ∀ (M:ℝ),1≤M → ∀ (σ:Measure (F→L[ℝ]Target k)) [IsFiniteMeasure σ],σ univ≤1 →
      (∀ᵐ U ∂σ,‖U‖≤Rσ) →
      (∃ Tr:F→L[ℝ]Coord F (Target k),(∀ x,‖Tr x‖=‖P.ker.orthogonalProjection x‖) ∧
        ∀ θ∈Ω,∀ y,σ.map (fun U=>Tr (U.adjoint θ)) (closedBall y M⁻¹)≤A_tube*ENNReal.ofReal (M^(-α))) →
      (∫⁻ U,bandNorm (dilated (𝓕⁻ (g : Target k→ℂ)) (M^2)) (ξ.map ((P+M⁻¹ • U) ∘ emb)) ∂σ)≤H*ENNReal.ofReal (M^(-c)) := by
  classical
  intro μ ξ Hgrid Hjoint
  by_cases empty:D=∅
  · refine ⟨1,by norm_num,0,by simp,∅,isOpen_empty,by simp [empty],fun P hp=>False.elim hp⟩
  obtain ⟨P₀,hP₀⟩:=Set.nonempty_iff_ne_empty.mpr empty
  letI : Nonempty (Fin k):=⟨⟨0,hk⟩⟩
  obtain ⟨y,hy⟩:=exists_ne (0:Target k)
  have hne:P₀≠0:=by intro e;obtain ⟨x,hx⟩:=hOnto P₀ hP₀ y;rw [e] at hx;exact hy hx.symm
  let Mat:=F→L[ℝ]Target k
  letI : Nontrivial Mat:=⟨⟨P₀,0,hne⟩⟩
  let m:=Module.finrank ℝ Mat
  have hm:0<m:=Module.finrank_pos
  obtain ⟨e,U,hInv,hSmall⟩:=RawBoundedMatrixChart.chart (X:=Mat) Rσ hRσ
  obtain ⟨b,hd',hc',⟨f⟩⟩:=RawBoundedMatrixChart.tools_for_chart hm
  letI:=hd';letI:=hc'
  let n:=Module.finrank ℤ (lattice b)+1
  obtain ⟨c,hc,H,hH,O,hO,hDO,G⟩:=OriginalPhysicalGain.gain hk p L b' code hE rec d hL hmin hd hB hmax pad R₀ hR₀ hr emb (EuclideanSpace.basisFun (Fin k) ℝ)
    b f n (Nat.lt_succ_self _) R hR g hg Ω hΩ hΩR hgΩ D hD hOnto ‖U‖ (norm_nonneg _) hdim A_tube hAp α hα dim joint hsc hscJ hFull hStrict hinv hinvJ Hgrid Hjoint
  refine ⟨c,hc,H,hH,O,hO,hDO,?_⟩
  intro P hp M hM σ _ hσ hb hTube
  obtain ⟨Tr,hTr,hTube⟩:=hTube
  let ν:=σ.map e
  have hν:ν univ≤1:=by simpa only [ν,Measure.map_apply e.measurable MeasurableSet.univ,Set.preimage_univ] using hσ
  have hb':∀ᵐ v ∂ν,‖v‖≤(1/4:ℝ):=by
    apply (ae_map_iff e.measurable.aemeasurable (measurableSet_le continuous_norm.measurable measurable_const)).mpr
    filter_upwards [hb] with x hx;exact hSmall x hx
  have HH:=G P hp M hM U le_rfl ν hν hb' (by
    filter_upwards [ae_restrict_mem (hΩ.preimage (continuous_const_smul _).measurable)] with ζ hζ
    intro y
    let R₀':=P.ker.subtypeL.comp P.ker.orthogonalProjection
    let t:=M⁻¹ • ζ
    let obs:=fun V:Mat=>R₀' (V.adjoint t)
    have hobs:Measurable obs:=R₀'.continuous.measurable.comp (((ContinuousLinearMap.adjoint (𝕜:=ℝ) (E:=F) (F:=Target k)).continuous).clm_apply continuous_const).measurable
    change (σ.map e).map (obs ∘ U) (closedBall y M⁻¹)≤_
    rw [Measure.map_map (hobs.comp U.continuous.measurable) e.measurable,show (obs ∘ U) ∘ e=obs by funext x;change obs (U (e x))=obs x;rw [hInv]]
    exact RawTransverseChart.tube σ P Tr hTr t M⁻¹ _ (hTube t hζ) y)
  let ff:=fun x:Mat=>bandNorm (dilated (𝓕⁻ (g : Target k→ℂ)) (M^2)) (ξ.map ((P+M⁻¹ • x) ∘ emb))
  change (∫⁻ u,ff (U u) ∂σ.map e)≤H*ENNReal.ofReal (M^(-c)) at HH
  change (∫⁻ x,ff x ∂σ)≤H*ENNReal.ofReal (M^(-c))
  rw [←(RawBoundedMatrixChart.transported σ e U hInv).2 ff];exact HH
#print axioms raw
end ConditionalPowers.OriginalRawPhysicalBand
