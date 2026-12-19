import ConditionalPowers.ActualPrefixBand
import ConditionalPowers.PullbackTransverse
import ConditionalPowers.FiniteCellBand
import ConditionalPowers.JointCellKernel
import ConditionalPowers.JointBandToPhysical

/-! The whole local Fourier-to-physical cell estimate, conditional on
the stopped-prefix convolution cap, the tail projection cap, and
the frequency-wise parameter tube cap. -/
noncomputable section
universe uPrefix
set_option maxHeartbeats 3000000
namespace ConditionalPowers.ConditionalCellEstimate
open MeasureTheory Set Metric GaussianPairs ObservedGaussian OperatorDecay
  UnitAddTorus TorusChart TorusCell PowerExpansion DyadicEnergy StoppedCellPhase FiniteCellBand
  ActualPrefixBand PullbackTransverse JointCellKernel JointBandToPhysical LocalizedTail
open scoped FourierTransform ENNReal
variable {X F V W Y J I K : Type*} [MeasurableSpace X] [Fintype J] [Fintype I] [Fintype K]
  [MeasurableSpace I] [MeasurableSingletonClass I]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasurableSpace Y] [BorelSpace Y]

theorem conditional_stopped_cell_band_over_prefixes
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
    (r s : ℝ) (hs : 0≤s) (j : ℕ)
    (n : ℕ) (hn : 1≤n) (Rz Q : ℝ) (hRz : 0≤Rz) (hQ : 0<Q)
    (A_tail A_src A_tube : ℝ≥0∞)
    (hAt : A_tail<∞) (hAs : A_src<∞) (hAp : A_tube<∞)
    (α η : ℝ) :
    let β := (α-η)/(2*(n:ℝ))
    ∃ C D : ℝ≥0∞, C<∞ ∧ D<∞ ∧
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
        C*ENNReal.ofReal (((1+M*s)^j)⁻¹) +
        (volume (closedBall (0:V) (r+s)) * ENNReal.ofReal ((SchwartzMap.seminorm ℝ 0 0 g)^2) *
          (D*ENNReal.ofReal (M^(-β/2))))^(1/2:ℝ) := by
  dsimp only
  let β := (α-η)/(2*(n:ℝ))
  obtain ⟨Γ,hΓ,HΓ⟩ := pullback_transverse_over_prefixes (Y:=Y) (V:=V) (W:=W)
    n hn Rz Q hRz hQ A_src A_tube hAs hAp α η
  obtain ⟨D,hD,HD⟩ := affine_prefix_band_over_prefixes (X:=X) aV b e N hN a χ hχ hχs
    ρ L R hρ hL hR hχρ A_tail hAt β Γ hΓ.le
  obtain ⟨C,hC,HC⟩ := joint_band_to_physical (U:=W) g hg Ω hΩ hgΩ r s hs j
  refine ⟨C,D,hC,hD,?_⟩
  intro I _ _ _ M hM τ _ hτ p hp hp1 b₀ v hv P T B₀ U A B hU T₁ hAff hTa hT' hTn A₁ hTb hTail hZ
    hSrc σ _ hσ hχσ obs hObs hObs' S hS hTube center hCells
  have hM' : 0<M := by linarith
  let Z (i : I) := T (b₀ i)
  let fort (i : I) := M • P (b₀ i)
  let K₁ (ξ : V) (u : W) (i : I) := wave (M • obs (ξ,u)) (Z i)*wave ξ (fort i)
  let P₁ (i : I) (x : X) := P (v i x)
  let μ (u : W) := cellLaw (atomic (fun i=>ENNReal.ofReal (p i)) id) τ b₀ v P (U u) M
  let G (z : V×W) := applyKernel p (K₁ z.1)
      (fun i=>observedTransform τ (fun x=>P₁ i x+T₁ i x z.2) 1 z.1) z.2
  have hMeasObs (ξ : V) : Measurable (fun u : W=>obs (ξ,u)) :=
    hObs.comp (measurable_const.prodMk measurable_id)
  have hP₁ (i : I) : Measurable (P₁ i) :=
    P.continuous.measurable.comp (hv.comp (measurable_const.prodMk measurable_id))
  have hK₁ (i : I) : Measurable (fun z : V×W=>K₁ z.1 z.2 i) :=
    measurable_transverse_kernel obs hObs Z fort M i
  have hG : Measurable G := measurable_affine_kernel τ P₁ hP₁ T₁ hTa p K₁ hK₁
  have hMu (u : W) : IsFiniteMeasure (μ u) := by
    letI : IsFiniteMeasure (atomic (fun i=>ENNReal.ofReal (p i)) (id : I→I)) := ⟨by
      unfold atomic
      simp only [id_eq,Measure.finset_sum_apply,Measure.smul_apply,Measure.dirac_apply_of_mem
        (mem_univ _),smul_eq_mul,mul_one]
      exact ENNReal.sum_lt_top.mpr (fun i _=>ENNReal.ofReal_lt_top)⟩
    dsimp only [μ,cellLaw]
    infer_instance
  have hOp : ∀ᵐ ξ ∂(volume : Measure V).restrict S, ∀ f : I→ℂ,
      (∫ u, ‖applyKernel p (K₁ ξ) f u‖^2 ∂σ)≤(Γ*M^(-β))*sigma p f := by
    filter_upwards [hTube] with ξ hξ
    exact HΓ I M hM p hp hp1 Z hZ hSrc σ hσ (fun ξ u=>obs (ξ,u)) hMeasObs
      (fun ξ i=>wave ξ (fort i)) (fun _ _=>wave_norm _ _) ξ hξ.1 hξ.2
  have hSb : S⊆closedBall (0:V) (R*M) := by
    intro ξ hξ
    have h := hΩR (show M⁻¹ • ξ∈Ω by simpa only [hS,mem_preimage] using hξ)
    simp only [mem_closedBall,dist_zero_right,norm_smul_of_nonneg (inv_nonneg.mpr hM'.le),
      inv_mul_eq_div] at h ⊢
    exact (div_le_iff₀ hM').mp h
  have hBand := HD I M hM' τ hτ P₁ hP₁ T₁ hTa hT' hTn A₁ hTb hTail S hSb σ hχσ
    p hp hp1 K₁ hK₁ (fun ξ u i=>by simp [K₁,wave_norm]) hOp
  have hEq (z : V×W) : ‖BandConvolution.negChar (μ z.2) (M • z.1)‖=‖G z‖ := by
    obtain ⟨ξ,u⟩ := z
    have H := finite_cell_kernel_norm p hp τ b₀ v hv P (U u) T (A u) (B u) (hU u)
      ξ B₀ hM'.ne'
    simpa only [μ,G,K₁,Z,fort,P₁,hObs',hAff,applyKernel,add_assoc] using H
  apply HC M hM' σ hσ μ hMu center hCells G hG hEq _
  simpa only [hS,G] using hBand

/-- Specialization to one fixed finite prefix alphabet. -/
theorem conditional_stopped_cell_band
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
    (r s : ℝ) (hs : 0≤s) (j : ℕ)
    (n : ℕ) (hn : 1≤n) (Rz Q : ℝ) (hRz : 0≤Rz) (hQ : 0<Q)
    (A_tail A_src A_tube : ℝ≥0∞)
    (hAt : A_tail<∞) (hAs : A_src<∞) (hAp : A_tube<∞)
    (α η : ℝ) :
    let β := (α-η)/(2*(n:ℝ))
    ∃ C D : ℝ≥0∞, C<∞ ∧ D<∞ ∧
      ∀ (M : ℝ) (_ : 1≤M) (τ : Measure X) [IsFiniteMeasure τ] (_ : τ univ≤1)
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
        C*ENNReal.ofReal (((1+M*s)^j)⁻¹) +
        (volume (closedBall (0:V) (r+s)) * ENNReal.ofReal ((SchwartzMap.seminorm ℝ 0 0 g)^2) *
          (D*ENNReal.ofReal (M^(-β/2))))^(1/2:ℝ) := by
  obtain ⟨C,D,hC,hD,H⟩ := conditional_stopped_cell_band_over_prefixes (X:=X) (F:=F) (Y:=Y) aV b e N hN a χ hχ hχs ρ L R hρ hL hR hχρ g hg Ω hΩ hΩR hgΩ r s hs j n hn Rz Q hRz hQ A_tail A_src A_tube hAt hAs hAp α η
  exact ⟨C,D,hC,hD,H I⟩

end ConditionalPowers.ConditionalCellEstimate
