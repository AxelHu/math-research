import ConditionalPowers.OriginalPhysicalEstimate
import ConditionalPowers.CompactKernelFrame
import ConditionalPowers.ParameterChartCutoff
import Mathlib.Tactic
noncomputable section
set_option maxHeartbeats 750000
open MeasureTheory Set Metric
open scoped ENNReal FourierTransform
namespace ConditionalPowers.CompactPhysicalBand
open OrdinaryStop TransferStops BernoulliPrepend StoppedAffineProduct StoppedActiveCells StoppedCellWeights
  StoppedFloorCells StoppedDoubleDeletion BandDeletion LocalizedTail UnitAddTorus TorusChart TorusCell
  PowerExpansion DyadicEnergy GeometricMixtureDecay FixedKernelFrame TransverseParameterChart
variable {I : Type*} [Fintype I] [DecidableEq I] {Letters : I→Type*}
  [∀ i,Fintype (Letters i)] [∀ i,MeasurableSpace (Letters i)] [∀ i,MeasurableSingletonClass (Letters i)]
  {T : I→Type*} [∀ i,NormedAddCommGroup (T i)] [∀ i,NormedSpace ℝ (T i)]
  [∀ i,MeasurableSpace (T i)] [∀ i,BorelSpace (T i)] [∀ i,SecondCountableTopology (T i)]
  {F W J K : Type*} [Fintype J] [Fintype K]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W]
abbrev Target (k : ℕ) := EuclideanSpace ℝ (Fin k)

local instance kernelComplete {k:ℕ} (P:F→L[ℝ]Target k) : CompleteSpace P.ker := by
  letI : CompleteSpace F:=FiniteDimensional.complete ℝ F
  exact P.isClosed_ker.isComplete.completeSpace_coe

/-- Physical part of Proposition 4.2 for the original uncut product.
The output contains no test convolution on an intermediate cell. The two
source cap assumptions are *inputs* here: their construction requires the
separate stopped-prefix flattening and simultaneous-cap arguments. -/
theorem compact_power {k : ℕ} (p : ∀ i,Measure (Letters i)) [∀ i,IsProbabilityMeasure (p i)]
    (L : ∀ i,Letters i→T i→L[ℝ] T i) (b' : ∀ i,Letters i→T i)
    (code : ∀ i,(ℕ→Letters i)→T i) (hE : ∀ i,Measurable (code i))
    (rec : ∀ i x,code i x=b' i (x 0)+L i (x 0) (code i (fun j=>x (j+1))))
    (d : ∀ i,Letters i→ℝ) (hL : ∀ i a x,‖L i a x‖=Real.exp (-d i a)*‖x‖)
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
    (A_tail A_src A_tube : ℝ≥0∞) (hAt : A_tail<∞) (hAs : A_src<∞) (hAp : A_tube<∞)
    (α η : ℝ) (hη : η<α) (e₁ e₂ : ℝ) (he₁ : 0<e₁) (he₂ : 0<e₂)
    (C₁ C₂ : ℝ≥0∞) (hC₁ : C₁<∞) (hC₂ : C₂<∞) :
    let β := (α-η)/(2*(n:ℝ))
    let μ := addressLaw p
    let ξ := μ.map (fun a:Addr Letters=>fun i=>code i (a i))
    let c := min (min 1 (β/4)) (min e₁ e₂)
    0<c ∧ ∃ H : ℝ≥0∞,H<∞ ∧ ∃ O : Set (F→L[ℝ] Target k),IsOpen O ∧ D⊆O ∧ ∀ P∈O,
      ∃ Tr : F→L[ℝ] Coord F (Target k), ‖Tr‖≤1 ∧ (∀ x,‖Tr x‖=‖P.ker.orthogonalProjection x‖) ∧ ∀ (M : ℝ) (_ : 1≤M) (Nw : I→ℕ)
      (hNw : ∀ i x,Real.log M≤elapsed (d i) x (Nw i))
      (h : Words Letters Nw→ℝ) (τ : Measure (∀ i,T i)) [IsFiniteMeasure τ] (_ : τ≤ξ)
      (U : W→L[ℝ](F→L[ℝ] Target k)) (_ : ‖U‖≤KU)
      (σ : Measure W) [IsFiniteMeasure σ] (_ : σ univ≤1) (_ : ∀ᵐ u ∂σ,‖u‖≤(1/4:ℝ)),
      let Wd := read d (fun _=>Real.log M) Nw hNw pad
      let pw := fun w=>μ.real (Wd ⁻¹' {w})
      let b₀ := fun w=>emb (shift L b' Nw pad w)
      let z := fun w=>M • P (b₀ w)
      let lab := label z
      let obs := fun t : Target k×W=>Tr ((U t.2).adjoint (M⁻¹ • t.1))
      (∀ w,0≤h w) → (∀ w,h w≤pw w) →
      (∀ᵐ ζ ∂(volume : Measure (Target k)).restrict ((fun ζ=>M⁻¹ • ζ) ⁻¹' Ω),
        ∀ y,σ.map (fun u=>obs (ζ,u)) (closedBall y M⁻¹)≤A_tube*ENNReal.ofReal (M^(-α))) →
      (∀ c:labels z, let E := active lab h c; let pc := fun i:E=>kept lab pw h c i
        (∀ (i:E) y,τ.map (fun x=>P (emb (frame L M Nw pad i x))) (closedBall y M⁻¹)≤A_tail*ENNReal.ofReal (M^(-(Module.finrank ℝ (Target k):ℝ)+β/2))) ∧
        ∀ y,atomic (fun t:Fin n→E=>ENNReal.ofReal (powerWeight pc t)) (powerPosition (fun i:E=>Tr (b₀ i))) (closedBall y M⁻¹)≤A_src*ENNReal.ofReal (M^(-(Module.finrank ℝ (Coord F (Target k)):ℝ)+η))) →
      ENNReal.ofReal (∑ w,(pw w-h w))≤C₁*ENNReal.ofReal (M^(-e₁)) →
      1-τ univ≤C₂*ENNReal.ofReal (M^(-e₂)) →
      (∫⁻ u,bandNorm (dilated (𝓕⁻ (g : Target k→ℂ)) (M^2)) (ξ.map ((P+M⁻¹ • U u) ∘ emb)) ∂σ) ≤
       H*ENNReal.ofReal (M^(-c)) := by
  classical
  intro β μ ξ c
  obtain ⟨C,hC,O,hO,hDO,hChart⟩ := CompactKernelFrame.compact_chart (W:=W) D hD hOnto
  obtain ⟨KP,hKP,hPd⟩ := hD.isBounded.exists_pos_norm_le
  let V : Set (F→L[ℝ] Target k) := {P | ‖P‖<KP+1}
  have hV : IsOpen V := isOpen_lt continuous_norm continuous_const
  obtain ⟨χ,hχ,hχρ,hχs,hχw⟩ := ParameterChartCutoff.cutoff b
  let Q := 1+KU*R
  have hQ : 0<Q := by dsimp [Q];positivity
  obtain ⟨hc,H,hH,hMain⟩ := OriginalPhysicalEstimate.physical_power (Y:=Coord F (Target k)) p L b' code hE rec d hL pad R₀ hR₀ hr emb aV b e N hN (fun _=>-1/2) χ hχ hχs (1/3) R (by norm_num) hR hχρ g hg Ω hΩ hΩR hgΩ (1/4) (KP+1) 1 KU (KU*C) (by norm_num) zero_le_one hKU (mul_nonneg hKU hC) n hn Q hQ A_tail A_src A_tube hAt hAs hAp α η hη e₁ e₂ he₁ he₂ C₁ C₂ hC₁ hC₂
  refine ⟨hc,H,hH,O∩V,hO.inter hV,fun P hP=>⟨hDO hP,(hPd P hP).trans_lt (lt_add_one _)⟩,?_⟩
  intro P hp
  obtain ⟨Tr,q,S,hTr,_,_,hNrm,hsplit⟩ := hChart P hp.1
  refine ⟨Tr,hTr,hNrm,?_⟩
  intro M hM Nw hNw h τ _ hτ U hu σ _ hσ hbounded Wd pw b₀ z lab obs hh hle hTube hCaps h₁ h₂
  obtain ⟨hsp,hobs,hB⟩ := hsplit U
  have hχσ : ∀ᵐ u ∂σ,u∈cell b (fun _=>-1/2) ∧ χ u=1 ∧ ‖u‖≤(1/4:ℝ) := by
    filter_upwards [hbounded] with u h
    exact ⟨ParameterChartCutoff.ball_cell b (by simpa only [mem_closedBall,dist_zero_right] using (h.trans (by norm_num : (1/4:ℝ)≤1/3))),hχw u h,h⟩
  have bP : ‖P‖≤KP+1 := (show ‖P‖<KP+1 from hp.2).le
  have bB : ‖pre U S‖≤KU*C := hB.trans (mul_le_mul_of_nonneg_right hu hC)
  apply hMain M hM Nw hNw h τ hτ P Tr U (pre U q) (pre U S) bP hTr hu bB hsp σ hσ hχσ hh hle _ hCaps h₁ h₂
  have hsMeas : MeasurableSet ((fun z:Target k=>M⁻¹ • z) ⁻¹' Ω) := (measurable_const.smul measurable_id) hΩ
  filter_upwards [hTube,ae_restrict_mem hsMeas] with ζ hζ hζ'
  simp only [hobs]
  refine ⟨?_,hζ⟩
  filter_upwards [hbounded] with u hub
  have ha : ‖M⁻¹ • ζ‖≤R := by simpa only [mem_closedBall,dist_zero_right] using hΩR hζ'
  have hUn : ‖U u‖≤KU := (U.le_opNorm u).trans ((mul_le_mul hu (hub.trans (by norm_num : (1/4:ℝ)≤1)) (norm_nonneg _) hKU).trans_eq (mul_one _))
  have hUa : ‖(U u).adjoint‖=‖U u‖ := (ContinuousLinearMap.adjoint (𝕜:=ℝ) (E:=F) (F:=Target k)).norm_map _
  have ha' : ‖(U u).adjoint (M⁻¹ • ζ)‖≤KU*R := ((U u).adjoint.le_opNorm _).trans (mul_le_mul (hUa.le.trans hUn) ha (norm_nonneg _) hKU)
  exact (Tr.le_opNorm _).trans ((mul_le_mul_of_nonneg_right hTr (norm_nonneg _)).trans (by rw [one_mul];dsimp [Q];linarith))
#print axioms compact_power
end ConditionalPowers.CompactPhysicalBand
