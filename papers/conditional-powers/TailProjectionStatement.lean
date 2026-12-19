import ConditionalPowers.StrictTailPhysicalBand
import ConditionalPowers.ProjectionInputs

noncomputable section
set_option maxHeartbeats 750000
open MeasureTheory Set Metric
open scoped ENNReal FourierTransform
namespace ConditionalPowers.TailProjectionStatement
open OrdinaryStop TransferStops BernoulliPrepend StoppedAffineProduct StoppedActiveCells StoppedCellWeights
  StoppedFloorCells StoppedDoubleDeletion BandDeletion LocalizedTail UnitAddTorus TorusChart TorusCell
  PowerExpansion DyadicEnergy GeometricMixtureDecay FixedKernelFrame TransverseParameterChart
variable {I : Type*} [Fintype I] [DecidableEq I] {Letters : I→Type*}
  [∀ i,Fintype (Letters i)] [∀ i,MeasurableSpace (Letters i)] [∀ i,MeasurableSingletonClass (Letters i)]
  {T : I→Type*} [∀ i,NormedAddCommGroup (T i)] [∀ i,NormedSpace ℝ (T i)]
  [∀ i,FiniteDimensional ℝ (T i)] [∀ i,MeasurableSpace (T i)] [∀ i,BorelSpace (T i)] [∀ i,SecondCountableTopology (T i)]
  {F W J K : Type*} [Fintype J] [Fintype K]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W]
abbrev Target (k : ℕ) := EuclideanSpace ℝ (Fin k)

local instance kernelComplete {k:ℕ} (P:F→L[ℝ]Target k) : CompleteSpace P.ker := by
  letI : CompleteSpace F:=FiniteDimensional.complete ℝ F
  exact P.isClosed_ker.isComplete.completeSpace_coe

/-- Projection inputs suffice for the unrestricted physical tail.
The conditional convolution estimate and the transverse test remain
as actual bounds, expressed in orthogonal coordinates. -/
theorem from_prefix {k : ℕ} (hk:0<k) (p : ∀ i,Measure (Letters i)) [∀ i,IsProbabilityMeasure (p i)]
    (hp : ∀ i a, 0 < p i {a})
    (L : ∀ i,Letters i→T i→L[ℝ] T i) (b' : ∀ i,Letters i→T i)
    (code : ∀ i,(ℕ→Letters i)→T i) (hE : ∀ i,Measurable (code i))
    (rec : ∀ i x,code i x=b' i (x 0)+L i (x 0) (code i (fun j=>x (j+1))))
    (d : ∀ i,Letters i→ℝ) (hL : ∀ i a x,‖L i a x‖=Real.exp (-d i a)*‖x‖)
    {bmin:ℝ} (hmin:0<bmin) (hd:∀ i a,bmin≤d i a)
    (pad : ∀ i,Letters i) (R₀ : ℝ) (hR₀ : 0≤R₀) (hr : ∀ a:Addr Letters,‖fun i=>code i (a i)‖≤R₀)
    (emb : (∀ i,T i)→L[ℝ] F) (aV : OrthonormalBasis K ℝ (Target k)) (b : OrthonormalBasis J ℝ W)
    [DiscreteTopology (lattice b)] [Countable (lattice b)]
    (e : ℕ ≃ (J→ℤ)) (N : ℕ) (hN : Module.finrank ℤ (lattice b)<N)
    (R : ℝ) (hR : 0≤R)
    (g : SchwartzMap (Target k) ℂ) (hg : HasCompactSupport (g : Target k→ℂ))
    (Ω : Set (Target k)) (hΩ : MeasurableSet Ω) (hΩR : Ω⊆closedBall 0 R) (hgΩ : ∀ z,z∉Ω → g z=0)
    (D : Set (F→L[ℝ] Target k)) (hD : IsCompact D) (hOnto : ∀ P∈D,Function.Surjective P)
    (KU : ℝ) (hKU : 0≤KU)
    (n : ℕ) (hn : 1≤n)
    (A_src A_tube : ℝ≥0∞) (hAs : A_src<∞) (hAp : A_tube<∞)
    (α η : ℝ) (hη : η<α) (e₁ : ℝ) (he₁ : 0<e₁)
    (C₁ : ℝ≥0∞) (hC₁ : C₁<∞)
    (dim:((∀ i,T i)→L[ℝ](Fin k→ℝ))→ℝ)
    (hl : LowerSemicontinuous dim)
    (hex : ∀ P : (∀ i,T i) →L[ℝ] (Fin k → ℝ),
      FibreMeasure.exactLocal (((addressLaw p).map (RealStopGeometry.eval code)).map P) (dim P))
    (hFull:∀ P∈D,dim ((EuclideanTailCap.supMap k).comp (P.comp emb))=k) :
    let μ := addressLaw p
    let ξ := μ.map (fun a:Addr Letters=>fun i=>code i (a i))
    ∃ c:ℝ,0<c ∧ ∃ H : ℝ≥0∞,H<∞ ∧ ∃ O : Set (F→L[ℝ] Target k),IsOpen O ∧ D⊆O ∧ ∀ P∈O,
      ∃ Tr : F→L[ℝ] Coord F (Target k), ‖Tr‖≤1 ∧ (∀ x,‖Tr x‖=‖P.ker.orthogonalProjection x‖) ∧ ∀ (M : ℝ) (_ : 1≤M) (Nw : I→ℕ)
      (hNw : ∀ i x,Real.log M≤elapsed (d i) x (Nw i))
      (h : Words Letters Nw→ℝ)
      (U : W→L[ℝ](F→L[ℝ] Target k)) (_ : ‖U‖≤KU)
      (σ : Measure W) [IsFiniteMeasure σ] (_ : σ univ≤1) (_ : ∀ᵐ u ∂σ,‖u‖≤(1/4:ℝ)),
      let Wd := read d (fun _=>Real.log M) Nw hNw pad
      let pw := fun w=>μ.real (Wd ⁻¹' {w})
      let b₀ := fun w=>emb (shift L b' Nw pad w)
      let z := fun w=>M • P (b₀ w)
      let lab := label z
      let obs := fun t : Target k×W=>(P.ker.subtypeL.comp P.ker.orthogonalProjection) ((U t.2).adjoint (M⁻¹ • t.1))
      (∀ w,0≤h w) → (∀ w,h w≤pw w) →
      (∀ᵐ ζ ∂(volume : Measure (Target k)).restrict ((fun ζ=>M⁻¹ • ζ) ⁻¹' Ω),
        ∀ y,σ.map (fun u=>obs (ζ,u)) (closedBall y M⁻¹)≤A_tube*ENNReal.ofReal (M^(-α))) →
      (∀ c:labels z, let E := active lab h c; let pc := fun i:E=>kept lab pw h c i
        ∀ y,atomic (fun t:Fin n→E=>ENNReal.ofReal (powerWeight pc t)) (powerPosition (fun i:E=>(P.ker.subtypeL.comp P.ker.orthogonalProjection) (b₀ i))) (closedBall y M⁻¹)≤A_src*ENNReal.ofReal (M^(-(Module.finrank ℝ (Coord F (Target k)):ℝ)+η))) →
      ENNReal.ofReal (∑ w,(pw w-h w))≤C₁*ENNReal.ofReal (M^(-e₁)) →
      (∫⁻ u,bandNorm (dilated (𝓕⁻ (g : Target k→ℂ)) (M^2)) (ξ.map ((P+M⁻¹ • U u) ∘ emb)) ∂σ) ≤
       H*ENNReal.ofReal (M^(-c)) := by
  have hs : LowerSemicontinuous fun P : F →L[ℝ] Target k =>
      dim ((EuclideanTailCap.supMap k).comp (P.comp emb)) :=
    hl.comp (continuous_const.clm_comp (continuous_id.clm_comp continuous_const))
  obtain ⟨hv,hg'⟩ := GridJump.source_inputs p hp L b' code hE rec d hmin hd pad hL hr dim hl hex
  exact StrictTailPhysicalBand.from_prefix hk p L b' code hE rec d hL hmin hd pad R₀ hR₀ hr
    emb aV b e N hN R hR g hg Ω hΩ hΩR hgΩ D hD hOnto KU hKU n hn
    A_src A_tube hAs hAp α η hη e₁ he₁ C₁ hC₁ dim hs hFull hv hg'

#print axioms from_prefix
end ConditionalPowers.TailProjectionStatement
