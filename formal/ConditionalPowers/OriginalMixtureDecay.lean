import ConditionalPowers.OriginalCellDecay
import ConditionalPowers.StoppedObservedAverage
import ConditionalPowers.StoppedActiveCells
noncomputable section
universe uPrefix
set_option maxHeartbeats 3000000
namespace ConditionalPowers.OriginalMixtureDecay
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

theorem original_mixture_power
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

      ∀ (I : Type uPrefix) [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
        (C : Type*) [Fintype C] [DecidableEq C] (lab : I→C)
        (M : ℝ) (_ : 1≤M) (ξ τ : Measure X) [IsProbabilityMeasure ξ] [IsFiniteMeasure τ] (_ : τ≤ξ)
        (p h : I→ℝ) (_ : ∀ i,0≤p i) (_ : ∀ i,0≤h i) (_ : ∀ i,h i≤p i) (_ : ∑ i,p i≤1)
        (b₀ : I→F) (v : I→X→F) (_ : Measurable (Function.uncurry v))
        (P : F→L[ℝ] V) (T : F→L[ℝ] Y) (B₀ : C→V)
        (U : W→F→L[ℝ] V) (A : W→Y→L[ℝ] V) (B : W→V→L[ℝ] V)
        (_ : ∀ u,U u=(A u).comp T+(B u).comp P)
        (_ : Measurable (fun z : W×(I×X)=> (P+M⁻¹ • U z.1) (b₀ z.2.1+M⁻¹ • v z.2.1 z.2.2)))
        (σ : Measure W) [IsFiniteMeasure σ] (_ : σ univ≤1)
        (_ : ∀ᵐ u ∂σ, u∈cell b a ∧ χ u=1)
        (obs : V×W→Y) (_ : Measurable obs) (_ : ∀ ζ u,obs (ζ,u)=(A u).adjoint (M⁻¹ • ζ))
        (S : Set V) (_ : S=(fun z : V=>M⁻¹ • z) ⁻¹' Ω)
        (_ : ∀ᵐ ζ ∂(volume : Measure V).restrict S, (∀ᵐ u ∂σ,‖obs (ζ,u)‖≤Q) ∧
           ∀ y,σ.map (fun u=>obs (ζ,u)) (closedBall y M⁻¹)≤A_tube*ENNReal.ofReal (M^(-α))),
        (∀ c : C,
          let E := active lab h c
          let pc := fun i : E=>kept lab p h c i
          (∃ (T₁ : E→X→W→L[ℝ] V) (A₁ : E→V→ℝ),
            (∀ (i : E) x u,T₁ i x u=M⁻¹ • U u (v i x)+M⁻¹ • B u (M • P (b₀ i)-B₀ c)) ∧
            (∀ i,Measurable (fun z : W×X=>T₁ i z.2 z.1)) ∧
            (∀ i ζ, Measurable (fun x=>(T₁ i x).adjoint ζ)) ∧
            (∀ i x,‖T₁ i x‖≤L/M) ∧ (∀ i ζ x,‖(T₁ i x).adjoint ζ‖≤A₁ i ζ)) ∧
          (∀ (i : E) z,τ.map (fun x=>P (v i x)) (closedBall z M⁻¹)≤
             A_tail*ENNReal.ofReal (M^(-(Module.finrank ℝ V:ℝ)+β/2))) ∧
          (∀ i : E,‖T (b₀ i)‖≤Rz) ∧
          (∀ z, atomic (fun t : Fin n→E=>ENNReal.ofReal (powerWeight pc t))
            (powerPosition (fun i:E=>T (b₀ i))) (closedBall z M⁻¹)≤A_src*ENNReal.ofReal (M^(-(Module.finrank ℝ Y:ℝ)+η))) ∧
          (∀ᵐ u ∂σ, ∀ᵐ y ∂(mixture pc τ (fun i x=>(P+M⁻¹ • U u) (b₀ i+M⁻¹ • v i x))),
            dist y (M⁻¹ • B₀ c)≤r/M)) →
        (∫⁻ u,bandNorm (dilated (𝓕⁻ (g : V→ℂ)) (M^2))
          (mixture p ξ (fun i x=>(P+M⁻¹ • U u) (b₀ i+M⁻¹ • v i x))) ∂σ) ≤
          H*ENNReal.ofReal (M^(-min 1 (β/4))) +
           (∫⁻ z,‖(𝓕⁻ (g : V→ℂ)) z‖ₑ)*(ENNReal.ofReal (∑ i,(p i-h i))+(1-τ univ)) := by
  dsimp only
  obtain ⟨H,hH,HC⟩ := original_cell_power (X:=X) (F:=F) (Y:=Y) aV b e N hN a χ hχ hχs ρ L R hρ hL hR hχρ g hg Ω hΩ hΩR hgΩ r n hn Rz Q hRz hQ A_tail A_src A_tube hAt hAs hAp α η hη
  refine ⟨H,hH,?_⟩
  intro I _ _ _ C _ _ lab M hM ξ τ _ _ hτ p h hp hh hle ht b₀ v hv P T B₀ U A B hU hObs σ _ hσ hχσ obs hom hobs S hS hTube hCells
  have hMp : 0<M := by linarith
  have hτ1 : τ univ≤1 := (hτ univ).trans_eq measure_univ
  let Φ := 𝓕⁻ g
  have hΦ : (𝓕⁻ (g : V→ℂ))=(Φ : V→ℂ) := (SchwartzMap.fourierInv_coe g).symm
  rw [hΦ]
  let F₀ := fun z : W×(I×X)=>(P+M⁻¹ • U z.1) (b₀ z.2.1+M⁻¹ • v z.2.1 z.2.2)
  apply StoppedObservedAverage.average σ hσ lab p h hp hh hle ht ξ τ hτ F₀ hObs (Φ : V→ℂ) Φ.continuous.measurable (SchwartzMap.seminorm ℝ 0 0 Φ) (SchwartzMap.norm_le_seminorm ℝ Φ) (M^2) (sq_pos_of_pos hMp)
  intro c
  let E := active lab h c
  let pc := fun i : E=>kept lab p h c i
  have hpc (i : E) : 0≤pc i := kept_nonneg lab p h hp hh c i
  have hpc1 : ∑ i,pc i≤1 := mass_le_one lab p h hp hh hle c
  have hv' : Measurable (Function.uncurry (fun (i:E) x=>v i x)) := hv.comp ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd)
  obtain ⟨⟨T₁,A₁,hAff,hTa,hTm,hTn,hTb⟩,hTail,hZ,hSrc,hSupport⟩ := hCells c
  have he (u : W) := StoppedAtomicMixture.cell pc τ (fun i:E=>b₀ i) (fun i:E=>v i) hv' P (U u) M
  have hLaw (u : W) : mixture (kept lab p h c) τ (fun i x=>F₀ (u,i,x))=
      cellLaw (atomic (fun i:E=>ENNReal.ofReal (pc i)) id) τ (fun i:E=>b₀ i) (fun i:E=>v i) P (U u) M :=
    (supported lab p h c τ _).trans (he u)
  simp_rw [hLaw]
  rw [←hΦ]
  apply HC E M hM τ hτ1 pc hpc hpc1 (fun i:E=>b₀ i) (fun i:E=>v i) hv' P T (B₀ c) U A B hU T₁ hAff hTa hTm hTn A₁ hTb hTail hZ hSrc σ hσ hχσ obs hom hobs S hS hTube (fun _=>M⁻¹ • B₀ c)
  filter_upwards [hSupport] with u hu
  exact ⟨CellSupport.atomic_cell_mass pc hpc hpc1 τ hτ1 _ _ hv' P (U u) M,(he u) ▸ hu⟩

#print axioms original_mixture_power
end ConditionalPowers.OriginalMixtureDecay
