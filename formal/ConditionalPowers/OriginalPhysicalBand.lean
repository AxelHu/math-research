import ConditionalPowers.GeometricMixtureDecay
import ConditionalPowers.ClippedProductLaw
import ConditionalPowers.AffineJointMeasurable
import Mathlib.Tactic
noncomputable section
set_option maxHeartbeats 650000
open MeasureTheory Set Metric
open scoped ENNReal FourierTransform
namespace ConditionalPowers.OriginalPhysicalBand
open OrdinaryStop TransferStops BernoulliPrepend StoppedAffineProduct StoppedActiveCells StoppedCellWeights
  StoppedFloorCells StoppedDoubleDeletion BandDeletion LocalizedTail UnitAddTorus TorusChart TorusCell
  PowerExpansion DyadicEnergy GeometricMixtureDecay
variable {I : Type*} [Fintype I] [DecidableEq I] {Letters : I→Type*}
  [∀ i,Fintype (Letters i)] [∀ i,MeasurableSpace (Letters i)] [∀ i,MeasurableSingletonClass (Letters i)]
  {T : I→Type*} [∀ i,NormedAddCommGroup (T i)] [∀ i,NormedSpace ℝ (T i)]
  [∀ i,MeasurableSpace (T i)] [∀ i,BorelSpace (T i)] [∀ i,SecondCountableTopology (T i)]
  {F W Y J K : Type*} [Fintype J] [Fintype K]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasurableSpace Y] [BorelSpace Y]
abbrev Target (k : ℕ) := EuclideanSpace ℝ (Fin k)

/-- Physical part of Proposition 4.2 for the original uncut product.
The output contains no test convolution on an intermediate cell. The two
source cap assumptions are *inputs* here: their construction requires the
separate stopped-prefix flattening and simultaneous-cap arguments. -/
theorem physical {k : ℕ} (p : ∀ i,Measure (Letters i)) [∀ i,IsProbabilityMeasure (p i)]
    (L : ∀ i,Letters i→T i→L[ℝ] T i) (b' : ∀ i,Letters i→T i)
    (code : ∀ i,(ℕ→Letters i)→T i) (hE : ∀ i,Measurable (code i))
    (rec : ∀ i x,code i x=b' i (x 0)+L i (x 0) (code i (fun j=>x (j+1))))
    (d : ∀ i,Letters i→ℝ) (hL : ∀ i a x,‖L i a x‖=Real.exp (-d i a)*‖x‖)
    (pad : ∀ i,Letters i) (R₀ : ℝ) (hR₀ : 0≤R₀) (hr : ∀ a:Addr Letters,‖fun i=>code i (a i)‖≤R₀)
    (emb : (∀ i,T i)→L[ℝ] F) (aV : OrthonormalBasis K ℝ (Target k)) (b : OrthonormalBasis J ℝ W)
    [DiscreteTopology (lattice b)] [Countable (lattice b)]
    (e : ℕ ≃ (J→ℤ)) (N : ℕ) (hN : Module.finrank ℤ (lattice b)<N) (a : J→ℝ)
    (χ : SchwartzMap W ℂ) (hχ : HasCompactSupport (χ : W→ℂ)) (hχs : tsupport (χ : W→ℂ)⊆cell b a)
    (ρ R : ℝ) (hρ : 0≤ρ) (hR : 0≤R) (hχρ : tsupport (χ : W→ℂ)⊆closedBall 0 ρ)
    (g : SchwartzMap (Target k) ℂ) (hg : HasCompactSupport (g : Target k→ℂ))
    (Ω : Set (Target k)) (hΩ : MeasurableSet Ω) (hΩR : Ω⊆closedBall 0 R) (hgΩ : ∀ z,z∉Ω → g z=0)
    (Ru KP KT KU KB : ℝ) (hRu : 0≤Ru) (hKT : 0≤KT) (hKU : 0≤KU) (hKB : 0≤KB)
    (n : ℕ) (hn : 1≤n) (Q : ℝ) (hQ : 0<Q)
    (A_tail A_src A_tube : ℝ≥0∞) (hAt : A_tail<∞) (hAs : A_src<∞) (hAp : A_tube<∞)
    (α η : ℝ) (hη : η<α) :
    let β := (α-η)/(2*(n:ℝ))
    let μ := addressLaw p
    let ξ := μ.map (fun a:Addr Letters=>fun i=>code i (a i))
    ∃ H : ℝ≥0∞,H<∞ ∧ ∀ (M : ℝ) (_ : 1≤M) (Nw : I→ℕ)
      (hNw : ∀ i x,Real.log M≤elapsed (d i) x (Nw i))
      (h : Words Letters Nw→ℝ) (τ : Measure (∀ i,T i)) [IsFiniteMeasure τ] (_ : τ≤ξ)
      (P : F→L[ℝ] Target k) (Tr : F→L[ℝ]Y)
      (U : W→L[ℝ](F→L[ℝ] Target k)) (A : W→L[ℝ](Y→L[ℝ] Target k)) (B : W→L[ℝ](Target k→L[ℝ] Target k))
      (_ : ‖P‖≤KP) (_ : ‖Tr‖≤KT) (_ : ‖U‖≤KU) (_ : ‖B‖≤KB)
      (_ : ∀ u,U u=(A u).comp Tr+(B u).comp P)
      (σ : Measure W) [IsFiniteMeasure σ] (_ : σ univ≤1) (_ : ∀ᵐ u ∂σ,u∈cell b a ∧ χ u=1 ∧ ‖u‖≤Ru),
      let Wd := read d (fun _=>Real.log M) Nw hNw pad
      let pw := fun w=>μ.real (Wd ⁻¹' {w})
      let b₀ := fun w=>emb (shift L b' Nw pad w)
      let z := fun w=>M • P (b₀ w)
      let lab := label z
      let obs := fun t : Target k×W=>(A t.2).adjoint (M⁻¹ • t.1)
      (∀ w,0≤h w) → (∀ w,h w≤pw w) →
      (∀ᵐ ζ ∂(volume : Measure (Target k)).restrict ((fun ζ=>M⁻¹ • ζ) ⁻¹' Ω),
        (∀ᵐ u ∂σ,‖obs (ζ,u)‖≤Q) ∧ ∀ y,σ.map (fun u=>obs (ζ,u)) (closedBall y M⁻¹)≤A_tube*ENNReal.ofReal (M^(-α))) →
      (∀ c:labels z, let E := active lab h c; let pc := fun i:E=>kept lab pw h c i
        (∀ (i:E) y,τ.map (fun x=>P (emb (frame L M Nw pad i x))) (closedBall y M⁻¹)≤A_tail*ENNReal.ofReal (M^(-(Module.finrank ℝ (Target k):ℝ)+β/2))) ∧
        ∀ y,atomic (fun t:Fin n→E=>ENNReal.ofReal (powerWeight pc t)) (powerPosition (fun i:E=>Tr (b₀ i))) (closedBall y M⁻¹)≤A_src*ENNReal.ofReal (M^(-(Module.finrank ℝ Y:ℝ)+η))) →
      (∫⁻ u,bandNorm (dilated (𝓕⁻ (g : Target k→ℂ)) (M^2)) (ξ.map ((P+M⁻¹ • U u) ∘ emb)) ∂σ) ≤
       H*ENNReal.ofReal (M^(-min 1 (β/4)))+(∫⁻ z,‖(𝓕⁻ (g : Target k→ℂ)) z‖ₑ)*(ENNReal.ofReal (∑ w,(pw w-h w))+(1-τ univ)) := by
  classical
  intro β μ ξ
  let Rb := ‖emb‖*(2*R₀)
  let Rv := ‖emb‖*R₀
  have hrb : 0≤Rb := mul_nonneg emb.opNorm_nonneg (by linarith)
  have hrv : 0≤Rv := mul_nonneg emb.opNorm_nonneg hR₀
  obtain ⟨H,hH,HM⟩ := geometric_mixture_power (X:=∀ i,T i) (F:=F) (Y:=Y) aV b e N hN a χ hχ hχs ρ R hρ hR hχρ g hg Ω hΩ hΩR hgΩ Ru Rb Rv (Real.sqrt k) KP KU KB hRu hrv (Real.sqrt_nonneg _) hKU hKB n hn (KT*Rb) Q (mul_nonneg hKT hrb) hQ A_tail A_src A_tube hAt hAs hAp α η hη
  refine ⟨H,hH,?_⟩
  intro M hM Nw hNw h τ _ hτ P Tr U A B hp ht hu hb hsplit σ _ hσ hχσ Wd pw b₀ z lab obs hh hle hTube hCaps
  have hm : 0<M := by linarith
  let Vt := fun w x=>emb (frame L M Nw pad w (StoppedTailClipping.clip R₀ x))
  have hme : Measurable (fun a:Addr Letters=>fun i=>code i (a i)) := measurable_pi_lambda _ fun i=>(hE i).comp (measurable_pi_apply i)
  letI : IsProbabilityMeasure ξ := Measure.isProbabilityMeasure_map hme.aemeasurable
  have haes := SourceGeometryData.support p code hE R₀ hr
  obtain ⟨hVm,hProp⟩ := SourceGeometryData.bounded p L b' code rec d hL M hM Nw hNw pad R₀ hR₀ hr emb k P h hh hle
  have hP (u:W) := ClippedProductLaw.observed p L b' code hE rec d M hm Nw hNw pad R₀ hr emb (P+M⁻¹ • U u)
  have hZero := ClippedProductLaw.observed p L b' code hE rec d M hm Nw hNw pad R₀ hr emb (0 : F→L[ℝ] Target k)
  have he (u:W) : ξ.map ((P+M⁻¹ • U u) ∘ emb)=mixture pw ξ (fun w x=>(P+M⁻¹ • U u) (b₀ w+M⁻¹ • Vt w x)) := (hP u).2.2
  simp_rw [he]
  let Dm := Words Letters Nw
  have hjoint : Measurable (fun t : W×(Dm×(∀ i,T i))=>(P+M⁻¹ • U t.1) (b₀ t.2.1+M⁻¹ • Vt t.2.1 t.2.2)) := by
    have hb₀ : Measurable (b₀ : Dm→F) := measurable_of_finite b₀
    have hVm' : Measurable (Function.uncurry Vt) := hVm
    exact AffineJointMeasurable.joint P U M⁻¹ b₀ hb₀ Vt hVm'
  have hom : Measurable obs := by
    have hc : Continuous (fun t:Target k×W=>(A t.2).adjoint (M⁻¹ • t.1)) :=
      (((ContinuousLinearMap.adjoint (𝕜:=ℝ) (E:=Y) (F:=Target k)).continuous.comp A.continuous).comp continuous_snd).clm_apply (continuous_const.smul continuous_fst)
    exact hc.measurable
  apply HM Dm (labels z) lab M hM ξ τ hτ pw h hZero.1 hh hle hZero.2.1.le b₀ Vt hVm P Tr (fun c=>center c.val) U A B hp hu hb hsplit hjoint σ hσ hχσ obs hom (fun _ _=>rfl) _ rfl hTube
  intro c
  obtain ⟨hpos,hV,hfloor⟩ := hProp c
  obtain ⟨hTail,hSrc⟩ := hCaps c
  refine ⟨hpos,hV,hfloor,?_,?_,hSrc⟩
  · intro i y
    have eq := StoppedTailClipping.law ξ τ hτ R₀ haes (fun x=>P (emb (frame L M Nw pad i.val x)))
    exact (congrArg (fun ν : Measure (Target k)=>ν (closedBall y M⁻¹)) eq).le.trans (hTail i y)
  · intro i
    exact (Tr.le_opNorm _).trans (mul_le_mul ht (hpos i) (norm_nonneg _) hKT)

#print axioms physical
end ConditionalPowers.OriginalPhysicalBand
