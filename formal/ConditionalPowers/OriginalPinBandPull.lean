import ConditionalPowers.BandFiniteMixture
import ConditionalPowers.OriginalPinMatrixBand
import Mathlib.Tactic
noncomputable section
open Set MeasureTheory Metric Function
open scoped ENNReal
namespace ConditionalPowers.OriginalPinBandPull
open BandDeletion LocalizedTail TubeGridLabels FixedKernelFrame
variable {A X F:Type*} [MeasurableSpace A] [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
local instance cF:CompleteSpace F:=FiniteDimensional.complete ℝ F
local instance cK {k:ℕ} (P:F→L[ℝ]E k):CompleteSpace P.ker:=P.isClosed_ker.isComplete.completeSpace_coe
/-- Each surviving pin word uses its actual row map. Pulling the raw
matrix band back is exact; there is no linearization error here. -/
theorem word {k:ℕ} [MeasurableSpace (F→L[ℝ]E k)] [BorelSpace (F→L[ℝ]E k)]
    (ξ:Measure X) [SFinite ξ] (μ τ:Measure A) (le:τ≤μ) (hμ:μ univ≤1)
    (φ:E k→ℂ) (mf:Measurable φ) (emb:X→L[ℝ]F) (P:F→L[ℝ]E k) (onto:Surjective P)
    (row:A→F→L[ℝ]E k) (meas:Measurable row) (M:ℝ) (hm:0<M) (R:ℝ) (K H:ℝ≥0∞) (Ω:Set (E k)):
    let U:=fun x=>M • (row x-P)
    (∀ᵐ x ∂τ,‖U x‖≤R) →
    (∀ θ∈Ω,∀ y:F,μ {x|dist (P.ker.subtypeL (P.ker.orthogonalProjection ((U x).adjoint θ))) y≤M⁻¹}≤K) →
    (∀ (σ:Measure (F→L[ℝ]E k)) [IsFiniteMeasure σ],σ univ≤1 → (∀ᵐ W ∂σ,‖W‖≤R) →
      (∃ T:F→L[ℝ]Coord F (E k),(∀ x,‖T x‖=‖P.ker.orthogonalProjection x‖) ∧
        ∀ θ∈Ω,∀ y,σ.map (fun W=>T (W.adjoint θ)) (closedBall y M⁻¹)≤K) →
      (∫⁻ W,bandNorm φ (ξ.map ((P+M⁻¹ • W) ∘ emb)) ∂σ)≤H) →
    (∫⁻ x,bandNorm φ (ξ.map (row x ∘ emb)) ∂τ)≤H:=by
  intro U norm cap gain
  let σ:=τ.map U
  have mU:Measurable U:=measurable_const.smul (meas.sub measurable_const)
  obtain ⟨mass,nm,chart⟩:=OriginalPinMatrixBand.push P onto U mU μ τ le hμ Ω K R M⁻¹ norm cap
  haveI:IsFiniteMeasure σ:=⟨mass.trans_lt ENNReal.one_lt_top⟩
  have g:=gain σ mass nm chart
  let f:=fun W:F→L[ℝ]E k=>bandNorm φ (ξ.map ((P+M⁻¹ • W) ∘ emb))
  have m:Measurable f:=by
    let q:=fun z:(F→L[ℝ]E k)×X=>(P+M⁻¹ • z.1) (emb z.2)
    have hq:Continuous q:=(continuous_const.add (continuous_const.smul continuous_fst)).clm_apply (emb.continuous.comp continuous_snd)
    exact BandFiniteMixture.band_norm_moving_map ξ φ mf q hq.measurable
  change (∫⁻ W,f W ∂τ.map U)≤H at g
  rw [lintegral_map m mU] at g
  convert g using 1
  apply lintegral_congr;intro x
  have eq:P+M⁻¹ • U x=row x:=by change P+M⁻¹ • (M • (row x-P))=_;rw [smul_smul,inv_mul_cancel₀ hm.ne',one_smul];abel
  dsimp only [f];rw [eq]
#print axioms word
end ConditionalPowers.OriginalPinBandPull
