import ConditionalPowers.OriginalMixtureDecay
import ConditionalPowers.StoppedGeometryInputs
import ConditionalPowers.StoppedObservedAverage
import ConditionalPowers.StoppedActiveCells
noncomputable section
universe uPrefix
set_option maxHeartbeats 3000000
namespace ConditionalPowers.GeometricMixtureDecay
open OriginalMixtureDecay StoppedGeometryInputs
open OriginalCellDecay StoppedCellWeights StoppedAtomicMixture StoppedDoubleDeletion StoppedActiveCells StoppedObservedAverage BandDeletion
open ConditionalCellEstimate
open MeasureTheory Set Metric GaussianPairs ObservedGaussian OperatorDecay
  UnitAddTorus TorusChart TorusCell PowerExpansion DyadicEnergy StoppedCellPhase FiniteCellBand
  ActualPrefixBand PullbackTransverse JointCellKernel JointBandToPhysical LocalizedTail
open scoped FourierTransform ENNReal
variable {X F V W Y J K : Type*} [MeasurableSpace X] [Fintype J] [Fintype K]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasurableSpace Y] [BorelSpace Y]

theorem geometric_mixture_power
    (aV : OrthonormalBasis K ℝ V) (b : OrthonormalBasis J ℝ W)
    [DiscreteTopology (lattice b)] [Countable (lattice b)]
    (e : ℕ ≃ (J→ℤ)) (N : ℕ) (hN : Module.finrank ℤ (lattice b)<N) (a : J→ℝ)
    (χ : SchwartzMap W ℂ) (hχ : HasCompactSupport (χ : W→ℂ))
    (hχs : tsupport (χ : W→ℂ) ⊆ cell b a)
    (ρ R : ℝ) (hρ : 0≤ρ) (hR : 0≤R)
    (hχρ : tsupport (χ : W→ℂ)⊆closedBall 0 ρ)
    (g : SchwartzMap V ℂ) (hg : HasCompactSupport (g : V→ℂ))
    (Ω : Set V) (hΩ : MeasurableSet Ω) (hΩR : Ω⊆closedBall 0 R)
    (hgΩ : ∀ z, z∉Ω → g z=0)
    (Ru Rb Rv D KP KU KB : ℝ) (hRu : 0≤Ru) (hRv : 0≤Rv) (hD : 0≤D) (hKU : 0≤KU) (hKB : 0≤KB)
    (n : ℕ) (hn : 1≤n) (Rz Q : ℝ) (hRz : 0≤Rz) (hQ : 0<Q)
    (A_tail A_src A_tube : ℝ≥0∞)
    (hAt : A_tail<∞) (hAs : A_src<∞) (hAp : A_tube<∞)
    (α η : ℝ) (hη : η<α) :
    let β := (α-η)/(2*(n:ℝ))
    ∃ H : ℝ≥0∞, H<∞ ∧

      ∀ (I : Type uPrefix) [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
        (C : Type*) [Fintype C] [DecidableEq C] (lab : I→C)
        (M : ℝ) (_ : 1≤M) (ξ τ : Measure X) [IsProbabilityMeasure ξ] [IsFiniteMeasure τ] (_ : τ≤ξ)
        (p h : I→ℝ) (_ : ∀ i,0≤p i) (_ : ∀ i,0≤h i) (_ : ∀ i,h i≤p i) (_ : ∑ i,p i≤1)
        (b₀ : I→F) (v : I→X→F) (_ : Measurable (Function.uncurry v))
        (P : F→L[ℝ] V) (T : F→L[ℝ] Y) (B₀ : C→V)
        (U : W→L[ℝ](F→L[ℝ] V)) (A : W→L[ℝ](Y→L[ℝ] V)) (B : W→L[ℝ](V→L[ℝ] V))
        (_ : ‖P‖≤KP) (_ : ‖U‖≤KU) (_ : ‖B‖≤KB)
        (_ : ∀ u,U u=(A u).comp T+(B u).comp P)
        (_ : Measurable (fun z : W×(I×X)=> (P+M⁻¹ • U z.1) (b₀ z.2.1+M⁻¹ • v z.2.1 z.2.2)))
        (σ : Measure W) [IsFiniteMeasure σ] (_ : σ univ≤1)
        (_ : ∀ᵐ u ∂σ, u∈cell b a ∧ χ u=1 ∧ ‖u‖≤Ru)
        (obs : V×W→Y) (_ : Measurable obs) (_ : ∀ ζ u,obs (ζ,u)=(A u).adjoint (M⁻¹ • ζ))
        (S : Set V) (_ : S=(fun z : V=>M⁻¹ • z) ⁻¹' Ω)
        (_ : ∀ᵐ ζ ∂(volume : Measure V).restrict S, (∀ᵐ u ∂σ,‖obs (ζ,u)‖≤Q) ∧
           ∀ y,σ.map (fun u=>obs (ζ,u)) (closedBall y M⁻¹)≤A_tube*ENNReal.ofReal (M^(-α))),
        (∀ c : C,
          let E := active lab h c
          let pc := fun i : E=>kept lab p h c i
          (∀ i : E,‖b₀ i‖≤Rb) ∧ (∀ (i : E) x,‖v i x‖≤Rv) ∧ (∀ i : E,‖M • P (b₀ i)-B₀ c‖≤D) ∧
          (∀ (i : E) z,τ.map (fun x=>P (v i x)) (closedBall z M⁻¹)≤
             A_tail*ENNReal.ofReal (M^(-(Module.finrank ℝ V:ℝ)+β/2))) ∧
          (∀ i : E,‖T (b₀ i)‖≤Rz) ∧
          (∀ z, atomic (fun t : Fin n→E=>ENNReal.ofReal (powerWeight pc t))
            (powerPosition (fun i:E=>T (b₀ i))) (closedBall z M⁻¹)≤A_src*ENNReal.ofReal (M^(-(Module.finrank ℝ Y:ℝ)+η)))) →
        (∫⁻ u,bandNorm (dilated (𝓕⁻ (g : V→ℂ)) (M^2))
          (mixture p ξ (fun i x=>(P+M⁻¹ • U u) (b₀ i+M⁻¹ • v i x))) ∂σ) ≤
          H*ENNReal.ofReal (M^(-min 1 (β/4))) +
           (∫⁻ z,‖(𝓕⁻ (g : V→ℂ)) z‖ₑ)*(ENNReal.ofReal (∑ i,(p i-h i))+(1-τ univ))
 := by
  dsimp only
  let D₁ := KU*Rv+KB*D
  let L := D₁+1
  have hL : 0<L := by dsimp [L,D₁];positivity
  let r := D+KU*Ru*Rb+KP*Rv+KU*Ru*Rv
  obtain ⟨H,hH,HM⟩ := original_mixture_power (X:=X) (F:=F) (Y:=Y) aV b e N hN a χ hχ hχs ρ L R hρ hL hR hχρ g hg Ω hΩ hΩR hgΩ r n hn Rz Q hRz hQ A_tail A_src A_tube hAt hAs hAp α η hη
  refine ⟨H,hH,?_⟩
  intro I _ _ _ C _ _ lab M hM ξ τ _ _ hτ p h hp hh hle ht b₀ v hv P T B₀ U A B hpOp huOp hbOp hsplit hObs σ _ hσ hw obs hom hobs S hS hTube hCells
  have hm : 0<M := by linarith
  apply HM I C lab M hM ξ τ hτ p h hp hh hle ht b₀ v hv P T B₀ U A B hsplit hObs σ hσ
    (hw.mono fun _ hu=>⟨hu.1,hu.2.1⟩) obs hom hobs S hS hTube
  intro c
  let E := active lab h c
  let pc := fun i:E=>kept lab p h c i
  have hv' : Measurable (Function.uncurry (fun (i:E) x=>v i x)) := hv.comp ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd)
  obtain ⟨hb,hvB,hD',hTail,hZ,hSrc⟩ := hCells c
  obtain ⟨⟨T₁,A₁,hAff,hTa,hTm,hTn,hTb⟩,hSpt⟩ := StoppedGeometryInputs.data M hM τ ((hτ univ).trans_eq measure_univ)
    pc (fun i=>kept_nonneg lab p h hp hh c i) (mass_le_one lab p h hp hh hle c) (fun i:E=>b₀ i) (fun i:E=>v i) hv' P U B (B₀ c) Ru Rb Rv D KP KU KB hRu hRv hD hpOp huOp hbOp hb hvB hD' σ (hw.mono fun _ hu=>hu.2.2)
  have hbound : D₁/M≤L/M := div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hm.le
  exact ⟨⟨T₁,A₁,hAff,hTa,hTm,fun i x=>(hTn i x).trans hbound,hTb⟩,hTail,hZ,hSrc,hSpt⟩

#print axioms geometric_mixture_power
end ConditionalPowers.GeometricMixtureDecay
