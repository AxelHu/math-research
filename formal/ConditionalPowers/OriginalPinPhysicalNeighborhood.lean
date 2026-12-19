import ConditionalPowers.OriginalPhysicalGain
import ConditionalPowers.RawBoundedMatrixChart
import ConditionalPowers.RawTransverseChart
import ConditionalPowers.OriginalRawPhysicalBand
import Mathlib.Tactic
noncomputable section
set_option maxHeartbeats 950000
open MeasureTheory Set Metric
open scoped ENNReal FourierTransform
namespace ConditionalPowers.OriginalPinPhysicalNeighborhood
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
/-- The open neighborhood is selected *after* the pin exponent, tube coefficient and bounded-matrix radius. No uniform strictness is required of every nearby centre. -/
def Around {X:Type*} [MeasurableSpace X] {k:ℕ} [MeasurableSpace (F→L[ℝ]Target k)] [BorelSpace (F→L[ℝ]Target k)]
    [NormedAddCommGroup X] [NormedSpace ℝ X] (ξ:Measure X) (emb:X→L[ℝ]F) (g:SchwartzMap (Target k) ℂ)
    (Ω:Set (Target k)) (D:Set (F→L[ℝ]Target k)):Prop:=
    ∀ (α:ℝ),0<α → ∀ (Γ:ℝ≥0∞),Γ<∞ → ∀ Rσ:ℝ,0≤Rσ →
    ∃ c:ℝ,0<c ∧ ∃ H:ℝ≥0∞,H<∞ ∧ ∃ O:Set (F→L[ℝ]Target k),IsOpen O ∧ D⊆O ∧ ∀ P∈O,
      ∀ (M:ℝ),1≤M → ∀ (σ:Measure (F→L[ℝ]Target k)) [IsFiniteMeasure σ],σ univ≤1 →
      (∀ᵐ U ∂σ,‖U‖≤Rσ) →
      (∃ Tr:F→L[ℝ]Coord F (Target k),(∀ x,‖Tr x‖=‖P.ker.orthogonalProjection x‖) ∧
        ∀ θ∈Ω,∀ y,σ.map (fun U=>Tr (U.adjoint θ)) (closedBall y M⁻¹)≤Γ*ENNReal.ofReal (M^(-α))) →
      (∫⁻ U,bandNorm (dilated (𝓕⁻ (g : Target k→ℂ)) (M^2)) (ξ.map ((P+M⁻¹ • U) ∘ emb)) ∂σ)≤H*ENNReal.ofReal (M^(-c))
theorem source {k : ℕ} (hk:0<k) (p : ∀ i,Measure (Letters i)) [∀ i,IsProbabilityMeasure (p i)]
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
    (hdim:k<Module.finrank ℝ F)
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
    Around ξ emb g Ω D:=by
  intro μ ξ grid gridJ α hα Γ hΓ T hT
  exact OriginalRawPhysicalBand.raw hk p L b' code hE rec d hL hmin hd hB hmax pad R₀ hR₀ hr emb R hR g hg Ω hΩ hΩR hgΩ D hD hOnto T hT hdim Γ hΓ α hα dim joint hsc hscJ hFull hStrict hinv hinvJ grid gridJ
#print axioms source
end ConditionalPowers.OriginalPinPhysicalNeighborhood
