import ConditionalPowers.OriginalRawPhysicalBand
import ConditionalPowers.OriginalPlaneWindowInput
import ConditionalPowers.OriginalPlaneWindowMean
import Mathlib.Tactic
noncomputable section
set_option maxHeartbeats 950000
open MeasureTheory Set Metric
open scoped ENNReal FourierTransform
namespace ConditionalPowers.OriginalPlanePhysicalWindows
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

open Function WindowCell WindowLayer WindowIteration BandDeletion
variable {Z Y:Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
/-- Original Grassmann-window average. The input is the actual Frostman
parameter law and original source product, never a cylinder-wise gain,
tube cap, or externally chosen perturbation measure. -/
theorem windows {b k q : ℕ} (hk:0<k) (p : ∀ i,Measure (Letters i)) [∀ i,IsProbabilityMeasure (p i)]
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
    [MeasurableSpace (F→L[ℝ]Target k)] [BorelSpace (F→L[ℝ]Target k)]
    (hdim:k<Module.finrank ℝ F) (hq:1≤q) (hqb:q≤b)
    (H:Z→L[ℝ]Target k) (T':Z→L[ℝ]Y) (coord:∀ w,H w=0 → T' w=0 → w=0)
    (C:TubeGridLabels.E b→L[ℝ](Y→L[ℝ]Target k)) (hC:Surjective C)
    (D:Set (TubeGridLabels.E b×(F→L[ℝ]Z))) (hD:IsCompact D)
    (hRk:∀ z∈D,Module.finrank ℝ z.2.toLinearMap.range=q+k)
    (hsur:∀ z∈D,Surjective ((H+(C z.1).comp T').comp z.2))
    (compactΩ:IsCompact Ω) (nonzero:∀ θ∈Ω,θ≠0)
    (ν:Measure (TubeGridLabels.E b)) [IsProbabilityMeasure ν] (z₀:TubeGridLabels.E b) (R':ℝ) (hR':0≤R')
    (supp:∀ᵐ a ∂ν,a∈closedBall z₀ R') (C₀ γ α:ℝ) (hα:0<α) (hαγ:α<γ/2)
    (frost:∀ x r,0<r → r≤1 → ν.real (ball x r)≤C₀*r^(((b-q:ℕ):ℝ)+γ))
    (dim:((∀ i,T i)→L[ℝ](Fin k→ℝ))→ℝ) (joint:((∀ i,T i)→L[ℝ](Option (Fin k)→ℝ))→ℝ)
    (hsc:LowerSemicontinuous fun P:F→L[ℝ]Target k=>dim ((EuclideanTailCap.supMap k).comp (P.comp emb)))
    (hscJ:LowerSemicontinuous fun z:(F→L[ℝ]Target k)×Metric.sphere (0:F) 1=>
      joint ((join ((EuclideanTailCap.supMap k).comp z.1) (innerSL ℝ z.2.val)).comp emb))
    (full:∀ z∈D,dim ((EuclideanTailCap.supMap k).comp (((H+(C z.1).comp T').comp z.2).comp emb))=k)
    (strict:∀ z∈D,∀ v:F,‖v‖=1 → ((H+(C z.1).comp T').comp z.2) v=0 →
      (k:ℝ)<joint ((join ((EuclideanTailCap.supMap k).comp ((H+(C z.1).comp T').comp z.2)) (innerSL ℝ v)).comp emb))
    (hinv:∀ P G,G∈closure (NormalizedWordOperator.frames L d pad) → dim (P.comp G)=dim P)
    (hinvJ:∀ P G,G∈closure (NormalizedWordOperator.frames L d pad) → joint (P.comp G)=joint P) :
    let μ:=addressLaw p
    let ξ:=μ.map (fun a:Addr Letters=>fun i=>code i (a i))
    DimensionSourceCap.UniformGridInput ξ dim → DimensionSourceCap.UniformGridInput ξ joint →
    ∃ (Lw:ℕ) (c₀ K c₁:ℝ) (B₁:ℝ≥0∞),0<Lw ∧ 0<c₀ ∧ 0≤K ∧ 0<c₁ ∧ B₁<∞ ∧ ∀ S:ℝ,2≤S →
      ∃ (a:ℕ→Layer b) (B:Set (TubeGridLabels.E b)),MeasurableSet B ∧
        (∀ i<Lw,valid (a i) (b-q) (scale S i) α) ∧
        (∑ i∈Finset.range Lw,weight (a i))≤(Lw:ℝ≥0∞) ∧
        ν=(∑ i∈Finset.range Lw,total (a i))+ν.restrict B ∧ ν.real B≤K*S^(-c₀) ∧
        ∀ i<Lw,∀ j∈(a i).keys,∀ z∈D,z.1∈cell (scale S i)⁻¹ j →
        let M:=scale S i
        (∫⁻ x,bandNorm (dilated (𝓕⁻ (g:Target k→ℂ)) (M^2))
          (ξ.map (((H+(C x).comp T').comp z.2) ∘ emb)) ∂(a i).law j)≤B₁*ENNReal.ofReal (M^(-c₁)):=by
  classical
  intro μ ξ G₁ G₂
  let obs:=fun z:TubeGridLabels.E b×(F→L[ℝ]Z)=>(H+(C z.1).comp T').comp z.2
  have cont:Continuous obs:=(continuous_const.add ((C.continuous.comp continuous_fst).clm_comp continuous_const)).clm_comp continuous_snd
  obtain ⟨Lw,c₀,K,G,hLw,hc₀,hK,hG,hw⟩:=OriginalPlaneWindowInput.decompose hq hqb H T' coord C hC D hD hRk hsur Ω compactΩ nonzero ν z₀ R' hR' supp C₀ γ α hα hαγ frost
  let f:=fun z:TubeGridLabels.E b×(F→L[ℝ]Z)=>‖C‖*((b:ℝ)+1)*‖T'.comp z.2‖
  have hf:Continuous f:=continuous_const.mul ((continuous_const.clm_comp continuous_snd).norm)
  obtain ⟨bound,hb,hbound⟩:∃ r:ℝ,0≤r ∧ ∀ z∈D,f z≤r:=by
    by_cases hn:D.Nonempty
    · obtain ⟨z,hz,hx⟩:=hD.exists_isMaxOn hn hf.continuousOn
      exact ⟨max 0 (f z),le_max_left ..,fun x hx'=>(hx hx').trans (le_max_right ..)⟩
    · exact ⟨0,le_rfl,fun z hz=>False.elim (hn ⟨z,hz⟩)⟩
  have onto':∀ P∈obs '' D,Surjective P:=by rintro _ ⟨z,hz,rfl⟩;exact hsur z hz
  obtain ⟨c₁,hc₁,B₁,hB₁,O,_,hO,gain⟩:=OriginalRawPhysicalBand.raw hk p L b' code hE rec d hL hmin hd hB hmax pad R₀ hR₀ hr emb R hR g hg Ω hΩ hΩR hgΩ (obs '' D) (hD.image cont) onto' bound hb hdim G hG α hα dim joint hsc hscJ (by rintro _ ⟨z,hz,rfl⟩;exact full z hz) (by rintro _ ⟨z,hz,rfl⟩;exact strict z hz) hinv hinvJ G₁ G₂
  refine ⟨Lw,c₀,K,c₁,B₁,hLw,hc₀,hK,hc₁,hB₁,?_⟩;intro S hS
  obtain ⟨a,B',hB',hv,hW,dec,rem,tube⟩:=hw S hS
  refine ⟨a,B',hB',hv,hW,dec,rem,?_⟩;intro i hi j hj z hz hcell M
  let ν':=(a i).law j
  let U:=fun x:TubeGridLabels.E b=>(C (M • (x-z.1))).comp (T'.comp z.2)
  let σ:=ν'.map U
  have hM:1≤M:=scale_ge_one (by linarith) i
  obtain ⟨hσ,bσ,tσ⟩:=tube i hi j hj z hz hcell
  letI : IsFiniteMeasure σ:=⟨hσ.trans_lt ENNReal.one_lt_top⟩
  have bσ':∀ᵐ V ∂σ,‖V‖≤bound:=bσ.mono fun V hv=>hv.trans (hbound z hz)
  have gg:=gain (obs z) (hO ⟨z,hz,rfl⟩) M hM σ hσ bσ' tσ
  have mf:Measurable (dilated (𝓕⁻ (g:Target k→ℂ)) (M^2)):=by
    rw [←SchwartzMap.fourierInv_coe]
    exact measurable_const.mul ((𝓕⁻ g:SchwartzMap (Target k) ℂ).continuous.measurable.comp (measurable_const.smul measurable_id))
  exact (OriginalPlaneWindowMean.pull ξ ν' _ mf emb H T' z.2 C z.1 M (zero_lt_one.trans_le hM)).le.trans gg
#print axioms windows
end ConditionalPowers.OriginalPlanePhysicalWindows
