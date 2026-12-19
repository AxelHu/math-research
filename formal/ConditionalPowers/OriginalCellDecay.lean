import ConditionalPowers.ConditionalCellEstimate
import ConditionalPowers.StoppedPhysicalPower
noncomputable section
universe uPrefix
set_option maxHeartbeats 3000000
namespace ConditionalPowers.OriginalCellDecay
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

theorem original_cell_power
    (aV : OrthonormalBasis K ℝ V) (b : OrthonormalBasis J ℝ W)
    [DiscreteTopology (lattice b)] [Countable (lattice b)]
    (e : ℕ ≃ (J→ℤ)) (N : ℕ) (hN : Module.finrank ℤ (lattice b)<N) (a : J→ℝ)
    (χ : SchwartzMap W ℂ) (hχ : HasCompactSupport (χ : W→ℂ))
    (hχs : tsupport (χ : W→ℂ) ⊆ cell b a)
    (ρ L R : ℝ) (hρ : 0≤ρ) (hL : 0<L) (hR : 0≤R)
    (hχρ : tsupport (χ : W→ℂ)⊆closedBall 0 ρ)
    (g : SchwartzMap V ℂ) (hg : HasCompactSupport (g : V→ℂ))
    (Ω : Set V) (hΩ : MeasurableSet Ω) (hΩR : Ω⊆closedBall 0 R)
    (hgΩ : ∀ z, z∉Ω → g z=0)
    (r : ℝ)
    (n : ℕ) (hn : 1≤n) (Rz Q : ℝ) (hRz : 0≤Rz) (hQ : 0<Q)
    (A_tail A_src A_tube : ℝ≥0∞)
    (hAt : A_tail<∞) (hAs : A_src<∞) (hAp : A_tube<∞)
    (α η : ℝ) (hη : η<α) :
    let β := (α-η)/(2*(n:ℝ))
    ∃ H : ℝ≥0∞, H<∞ ∧
      ∀ (I : Type uPrefix) [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I] (M : ℝ) (_ : 1≤M) (τ : Measure X) [IsFiniteMeasure τ] (_ : τ univ≤1)
      (p : I→ℝ) (_ : ∀ i,0≤p i) (_ : ∑ i,p i≤1)
      (b₀ : I→F) (v : I→X→F) (_ : Measurable (Function.uncurry v))
      (P : F→L[ℝ] V) (T : F→L[ℝ] Y) (B₀ : V)
      (U : W→F→L[ℝ] V) (A : W→Y→L[ℝ] V) (B : W→V→L[ℝ] V)
      (_ : ∀ u, U u=(A u).comp T+(B u).comp P)
      (T₁ : I→X→W→L[ℝ] V)
      (_ : ∀ i x u, T₁ i x u=M⁻¹ • U u (v i x)+M⁻¹ • B u (M • P (b₀ i)-B₀))
      (_ : ∀ i, Measurable (fun z : W×X=>T₁ i z.2 z.1))
      (_ : ∀ i ξ, Measurable (fun x => (T₁ i x).adjoint ξ))
      (_ : ∀ i x, ‖T₁ i x‖≤L/M)
      (A₁ : I→V→ℝ) (_ : ∀ i ξ x, ‖(T₁ i x).adjoint ξ‖≤A₁ i ξ)
      (_ : ∀ i z, τ.map (fun x=>P (v i x)) (closedBall z M⁻¹)≤
        A_tail*ENNReal.ofReal (M^(-(Module.finrank ℝ V:ℝ)+β/2)))
      (_ : ∀ i, ‖T (b₀ i)‖≤Rz)
      (_ : ∀ z, atomic (fun t : Fin n→I=>ENNReal.ofReal (powerWeight p t))
           (powerPosition (fun i=>T (b₀ i))) (closedBall z M⁻¹)≤
           A_src*ENNReal.ofReal (M^(-(Module.finrank ℝ Y:ℝ)+η)))
      (σ : Measure W) [IsFiniteMeasure σ] (_ : σ univ≤1)
      (_ : ∀ᵐ u ∂σ, u∈cell b a ∧ χ u=1)
      (obs : V×W→Y) (_ : Measurable obs)
      (_ : ∀ ξ u, obs (ξ,u)=(A u).adjoint (M⁻¹ • ξ))
      (S : Set V) (_ : S=(fun z : V=>M⁻¹ • z) ⁻¹' Ω)
      (_ : ∀ᵐ ξ ∂(volume : Measure V).restrict S,
        (∀ᵐ u ∂σ, ‖obs (ξ,u)‖≤Q) ∧
        ∀ y, σ.map (fun u=>obs (ξ,u)) (closedBall y M⁻¹)≤A_tube*ENNReal.ofReal (M^(-α)))
      (center : W→V),
      let μ := fun u => cellLaw (atomic (fun i=>ENNReal.ofReal (p i)) id) τ b₀ v P (U u) M;
       (∀ᵐ u ∂σ, μ u univ≤1 ∧ ∀ᵐ y ∂μ u, dist y (center u)≤r/M) →
       (∫⁻ u,∫⁻ x, ‖smoothed (dilated (𝓕⁻ (g : V→ℂ)) (M^2)) (μ u) x‖ₑ ∂volume ∂σ) ≤
        H*ENNReal.ofReal (M^(-min 1 (β/4))) := by
  dsimp only
  let β := (α-η)/(2*(n:ℝ))
  have hβ : 0<β := div_pos (sub_pos.mpr hη) (by positivity)
  let K₀ := volume (closedBall (0:V) (r+1))*ENNReal.ofReal ((SchwartzMap.seminorm ℝ 0 0 g)^2)
  have hK : K₀<∞ := ENNReal.mul_lt_top ((isCompact_closedBall (0:V) (r+1)).measure_lt_top) ENNReal.ofReal_lt_top
  obtain ⟨C,D,hC,hD,H⟩ := conditional_stopped_cell_band_over_prefixes (X:=X) (F:=F) (Y:=Y) aV b e N hN a χ hχ hχs ρ L R hρ hL hR hχρ g hg Ω hΩ hΩR hgΩ r 1 (by norm_num) 1 n hn Rz Q hRz hQ A_tail A_src A_tube hAt hAs hAp α η
  obtain ⟨B',hB',hB⟩ := (StoppedPhysicalPower.rate hβ C K₀ D hC hK hD).2
  refine ⟨B',hB',?_⟩
  intro I _ _ _ M hM τ _ hτ p hp hp1 b₀ v hv P T B₀ U A B hU T₁ hAff hTa hT' hTn A₁ hTb hTail hZ hSrc σ _ hσ hχσ obs hObs hObs' S hS hTube center hCells
  have he := H I M hM τ hτ p hp hp1 b₀ v hv P T B₀ U A B hU T₁ hAff hTa hT' hTn A₁ hTb hTail hZ hSrc σ hσ hχσ obs hObs hObs' S hS hTube center hCells
  exact he.trans (by simpa only [mul_one,pow_one,K₀,β] using hB M hM)

#print axioms original_cell_power
end ConditionalPowers.OriginalCellDecay
