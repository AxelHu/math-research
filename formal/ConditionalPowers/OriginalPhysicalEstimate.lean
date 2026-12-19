import ConditionalPowers.OriginalPhysicalBand
import ConditionalPowers.AbsorbSourceLoss
import Mathlib.Tactic
noncomputable section
set_option maxHeartbeats 3500000
open MeasureTheory Set Metric
open scoped ENNReal FourierTransform
namespace ConditionalPowers.OriginalPhysicalEstimate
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
theorem physical_power {k : ℕ} (p : ∀ i,Measure (Letters i)) [∀ i,IsProbabilityMeasure (p i)]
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
    (α η : ℝ) (hη : η<α) (e₁ e₂ : ℝ) (he₁ : 0<e₁) (he₂ : 0<e₂)
    (C₁ C₂ : ℝ≥0∞) (hC₁ : C₁<∞) (hC₂ : C₂<∞) :
    let β := (α-η)/(2*(n:ℝ))
    let μ := addressLaw p
    let ξ := μ.map (fun a:Addr Letters=>fun i=>code i (a i))
    let c := min (min 1 (β/4)) (min e₁ e₂)
    0<c ∧ ∃ H : ℝ≥0∞,H<∞ ∧ ∀ (M : ℝ) (_ : 1≤M) (Nw : I→ℕ)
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
      ENNReal.ofReal (∑ w,(pw w-h w))≤C₁*ENNReal.ofReal (M^(-e₁)) →
      1-τ univ≤C₂*ENNReal.ofReal (M^(-e₂)) →
      (∫⁻ u,bandNorm (dilated (𝓕⁻ (g : Target k→ℂ)) (M^2)) (ξ.map ((P+M⁻¹ • U u) ∘ emb)) ∂σ) ≤
       H*ENNReal.ofReal (M^(-c)) := by
  classical
  intro β μ ξ c
  obtain ⟨H,hH,HM⟩ := OriginalPhysicalBand.physical (F:=F) (Y:=Y) p L b' code hE rec d hL pad R₀ hR₀ hr emb aV b e N hN a χ hχ hχs ρ R hρ hR hχρ g hg Ω hΩ hΩR hgΩ Ru KP KT KU KB hRu hKT hKU hKB n hn Q hQ A_tail A_src A_tube hAt hAs hAp α η hη
  let q := ∫⁻ z,‖(𝓕⁻ (g : Target k→ℂ)) z‖ₑ
  have hq : q<∞ := by
    dsimp only [q]
    rw [←SchwartzMap.fourierInv_coe g]
    exact (𝓕⁻ g).integrable.hasFiniteIntegral
  have hβ : 0<β := by
    dsimp only [β]
    exact div_pos (sub_pos.mpr hη) (by positivity)
  obtain ⟨hc,K',hK',hk⟩ := AbsorbSourceLoss.combine hβ he₁ he₂ H q C₁ C₂ hH hq hC₁ hC₂
  refine ⟨hc,K',hK',?_⟩
  intro M hM Nw hNw h τ _ hτ P Tr U A B hp ht hu hb hsplit σ _ hσ hχσ Wd pw b₀ z lab obs hh hle hTube hCaps h₁ h₂
  exact hk M hM _ _ _ (HM M hM Nw hNw h τ hτ P Tr U A B hp ht hu hb hsplit σ hσ hχσ hh hle hTube hCaps) h₁ h₂

#print axioms physical_power
end ConditionalPowers.OriginalPhysicalEstimate
