import ConditionalPowers.AffineModeBounds
import ConditionalPowers.ActualCoefficientDecay
import ConditionalPowers.FinitePrefixModes

/-! Quantitative Fourier bands of the actual finite stopped-prefix
affine amplitude, conditional on the transverse operator bound and
the original small-ball cap. -/
noncomputable section
universe uPrefix
set_option maxHeartbeats 3500000
namespace ConditionalPowers.ActualPrefixBand
open MeasureTheory Set Metric Filter UnitAddTorus TorusChart TorusCharacter TorusCell
  CutAmplitude ObservedGaussian OperatorDecay BandModes BandGain ActualCoefficientDecay
  AffineModeBounds FinitePrefixModes LatticeModes ActualTorusSeries
open scoped FourierTransform ENNReal Topology
variable {X V W J I K : Type*} [MeasurableSpace X] [Fintype J] [Fintype I] [Fintype K]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W]

/-- The coefficient and series estimates are used on the original
stopped-tail affine laws. Only the transverse operator estimate,
the source cap, and the actual cell bounds are inputs. -/
theorem affine_prefix_band_over_prefixes
    (aV : OrthonormalBasis K ℝ V) (b : OrthonormalBasis J ℝ W)
    [DiscreteTopology (lattice b)] [Countable (lattice b)]
    (e : ℕ ≃ (J→ℤ)) (N : ℕ) (hN : Module.finrank ℤ (lattice b)<N) (a : J→ℝ)
    (χ : SchwartzMap W ℂ) (hχ : HasCompactSupport (χ : W→ℂ))
    (hχs : tsupport (χ : W→ℂ) ⊆ cell b a)
    (ρ L R : ℝ) (hρ : 0≤ρ) (hL : 0<L) (hR : 0≤R)
    (hχρ : tsupport (χ : W→ℂ)⊆closedBall 0 ρ)
    (A : ℝ≥0∞) (hAf : A<∞) (β Γ : ℝ) (hΓ : 0≤Γ) :
    ∃ D : ℝ≥0∞, D<∞ ∧
      ∀ (I : Type uPrefix) [Fintype I] (M : ℝ) (_ : 0<M) (μ : Measure X) [IsFiniteMeasure μ] (_ : μ univ≤1)
      (P : I→X→V) (_ : ∀ i, Measurable (P i)) (T : I→X→W→L[ℝ] V)
      (_ : ∀ i, Measurable (fun p : W × X => T i p.2 p.1))
      (_ : ∀ i ξ, Measurable (fun x => (T i x).adjoint ξ))
      (_ : ∀ i x, ‖T i x‖≤L/M)
      (R' : I→V→ℝ) (_ : ∀ i ξ x, ‖(T i x).adjoint ξ‖≤R' i ξ)
      (_ : ∀ i z, μ.map (P i) (closedBall z M⁻¹)≤
        A*ENNReal.ofReal (M^(-(Module.finrank ℝ V:ℝ)+β/2)))
      (S : Set V) (_ : S⊆closedBall 0 (R*M))
      (σ : Measure W) [IsFiniteMeasure σ]
      (_ : ∀ᵐ u ∂σ, u∈cell b a ∧ χ u=1)
      (p : I→ℝ) (_ : ∀ i, 0≤p i) (_ : ∑ i,p i≤1)
      (Kern : V→W→I→ℂ)
      (_ : ∀ i, Measurable (fun z : V×W => Kern z.1 z.2 i))
      (_ : ∀ ξ u i, ‖Kern ξ u i‖≤1)
      (_ : ∀ᵐ ξ ∂(volume : Measure V).restrict S, ∀ f : I→ℂ,
           (∫ u, ‖applyKernel p (Kern ξ) f u‖^2 ∂σ)≤(Γ*M^(-β))*sigma p f),
      (let ν := (volume : Measure V).restrict S
       ∫⁻ z, ENNReal.ofReal (‖applyKernel p (Kern z.1)
           (fun i => observedTransform μ (fun x => P i x+T i x z.2) 1 z.1) z.2‖^2)
          ∂ν.prod σ) ≤ D*ENNReal.ofReal (M^(-β/2)) := by
  obtain ⟨D,hD,hCoeff⟩ := actual_coefficient_decay (X:=X)
    aV χ hχ ρ L R hρ hL hR hχρ A hAf (β/2) N
  let q (j : ℕ) := Real.sqrt D.toReal/(1+‖TorusCharacter.mode b (e j)‖)^N
  have hq (j : ℕ) : 0≤q j := by dsimp only [q]; positivity
  have hs (i : ℕ) : q i = Real.sqrt D.toReal/(1+‖modeL b (e i)‖)^N := rfl
  have hsQ₀ := summable_lattice_budget (lattice b) N hN (Real.sqrt D.toReal) (Real.sqrt_nonneg _)
  have hsQ₁ := hsQ₀.comp_injective ((modeL_injective b).comp e.injective)
  have hsQ : Summable q := hsQ₁.congr (fun i => (hs i).symm)
  let Q := (∑' j,ENNReal.ofReal (q j))^2
  have hQ : Q<∞ := by
    dsimp only [Q]
    rw [← ENNReal.ofReal_tsum_of_nonneg hq hsQ]
    exact ENNReal.pow_lt_top ENNReal.ofReal_lt_top
  refine ⟨ENNReal.ofReal Γ*Q,ENNReal.mul_lt_top ENNReal.ofReal_lt_top hQ,?_⟩
  intro I _ M hM μ _ hμ P hP T hTa hT' hTn R' hTb hCap S hS σ _ hσ p hp hp1 Kern hKm hKb hOp
  let ν := (volume : Measure V).restrict S
  have hν : ν≤(volume : Measure V).restrict (closedBall 0 (R*M)) :=
    Measure.restrict_mono_set volume hS
  letI : IsFiniteMeasure ν := ⟨(hν univ).trans_lt (by
    simpa only [Measure.restrict_apply MeasurableSet.univ,univ_inter]
      using (isCompact_closedBall (0:V) (R*M)).measure_lt_top)⟩
  let c (j : ℕ) (i : I) (ξ : V) :=
    𝓕 (cutSchwartz μ (P i) (hP i) (T i) ξ (hT' i ξ) (R' i ξ) (hTb i ξ) χ hχ : W→ℂ)
      (TorusCharacter.mode b (e j))
  let C (j : ℕ) (u : W) := mFourier (e j) (chart b u)
  let B : ℝ := ∫ u : W,‖χ u‖
  have hBnon : 0≤B := integral_nonneg (fun _ => norm_nonneg _)
  have hc (j : ℕ) (i : I) : Measurable (c j i) :=
    affine_coeff_measurable μ (P i) (hP i) (T i) (hTa i) (hT' i) (R' i) (hTb i)
      χ hχ (TorusCharacter.mode b (e j))
  have hcb (j : ℕ) (i : I) (ξ : V) : ‖c j i ξ‖≤B :=
    affine_coeff_bound μ hμ (P i) (hP i) (T i) ξ
      (hT' i ξ) (R' i ξ) (hTb i ξ) χ hχ (TorusCharacter.mode b (e j))
  have hcI (j : ℕ) (i : I) : Integrable (fun ξ=>‖c j i ξ‖^2) ν :=
    Integrable.of_bound ((hc j i).norm.pow_const 2).aestronglyMeasurable (B^2)
      (Filter.Eventually.of_forall fun ξ => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hcb j i ξ) 2)
  have hCmat (j : ℕ) : Measurable (C j) :=
    ((mFourier (e j)).continuous.comp (chart_isOpenQuotient b).continuous).measurable
  have hCn (j : ℕ) (u : W) : ‖C j u‖=1 := by
    simp only [C,mFourier,ContinuousMap.coe_mk,norm_prod,fourier_apply,Circle.norm_coe,Finset.prod_const_one]
  have hm (j : ℕ) : Measurable (BandModes.mode p Kern c C j) := by
    unfold BandModes.mode applyKernel
    apply ((hCmat j).comp measurable_snd).mul
    apply Finset.measurable_sum
    intro i hi
    exact (measurable_const.mul (hKm i)).mul ((hc j i).comp measurable_fst)
  have hmb (j : ℕ) (z : V×W) : ‖BandModes.mode p Kern c C j z‖≤B := by
    rw [BandModes.mode,norm_mul,hCn,one_mul,applyKernel]
    calc
      _ ≤ ∑ i, ‖(p i:ℂ)*Kern z.1 z.2 i*c j i z.1‖ := norm_sum_le _ _
      _ ≤ ∑ i, p i*B := Finset.sum_le_sum (fun i _ => ?_)
      _ ≤ B := by rw [← Finset.sum_mul]; exact mul_le_of_le_one_left hBnon hp1
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg (hp i)]
    exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (hp i) (hKb _ _ _))
      (norm_nonneg _)).trans (mul_le_mul_of_nonneg_left (hcb j i _) (hp i))
  have hmI (j : ℕ) : Integrable (fun z=>‖BandModes.mode p Kern c C j z‖^2) (ν.prod σ) :=
    Integrable.of_bound ((hm j).norm.pow_const 2).aestronglyMeasurable (B^2)
      (Filter.Eventually.of_forall fun z => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hmb j z) 2)
  have hcE (j : ℕ) (i : I) : (∫ ξ, ‖c j i ξ‖^2 ∂ν) ≤ (q j)^2*M^(β/2) := by
    have H₀ := hCoeff M hM μ hμ (P i) (hP i) (T i) (hTa i) (hT' i) (hTn i)
      (R' i) (hTb i) (hCap i) (TorusCharacter.mode b (e j))
    have H' : (∫⁻ ξ, ENNReal.ofReal (‖c j i ξ‖^2) ∂ν) ≤ _ :=
      (lintegral_mono' hν le_rfl).trans H₀
    have H := H'
    rw [← ofReal_integral_eq_lintegral_ofReal (hcI j i)
      (Filter.Eventually.of_forall fun _ => sq_nonneg _)] at H
    have Er : D*ENNReal.ofReal (((1+‖TorusCharacter.mode b (e j)‖)^(2*N))⁻¹)*ENNReal.ofReal (M^(β/2)) =
        ENNReal.ofReal ((q j)^2*M^(β/2)) := by
      nth_rw 1 [← ENNReal.ofReal_toReal hD.ne]
      rw [← ENNReal.ofReal_mul ENNReal.toReal_nonneg,← ENNReal.ofReal_mul (by positivity)]
      congr 1
      dsimp only [q]
      rw [div_pow,Real.sq_sqrt ENNReal.toReal_nonneg,← pow_mul,mul_comm N 2]
      simp only [div_eq_mul_inv]
    rw [Er] at H
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp H
  let F (z : V×W) := applyKernel p (Kern z.1)
    (fun i => observedTransform μ (fun x=>P i x+T i x z.2) 1 z.1) z.2
  have hLim : ∀ᵐ z ∂ν.prod σ,
      Tendsto (fun m : ℕ => ∑ j∈Finset.range m,BandModes.mode p Kern c C j z) atTop (𝓝 (F z)) := by
    filter_upwards [(Measure.quasiMeasurePreserving_snd (μ:=ν) (ν:=σ)).ae hσ] with z hz
    exact affine_prefix_mode_limit b e N hN a χ hχ hχs z.2 hz.1 hz.2 μ P hP T z.1
      (fun i => hT' i z.1) (fun i => R' i z.1) (fun i => hTb i z.1) p (Kern z.1 z.2)
  change (∫⁻ z, ENNReal.ofReal (‖F z‖^2) ∂ν.prod σ) ≤ _
  have H := integrated_series ν σ p hp hp1 Kern c C hCn
    (γ:=Γ*M^(-β)) (by positivity) (fun j => (q j)^2*M^(β/2))
    (fun _ => by positivity) hOp hcI hcE hmI (fun j => (hm j).aestronglyMeasurable) F hLim
  refine H.trans_eq ?_
  rw [ENNReal.ofReal_mul hΓ,mul_assoc,exact_modal_rate hM β q hq]
  dsimp only [Q]
  ac_rfl

/-- Specialization to one fixed finite prefix alphabet. -/
theorem affine_prefix_band
    (aV : OrthonormalBasis K ℝ V) (b : OrthonormalBasis J ℝ W)
    [DiscreteTopology (lattice b)] [Countable (lattice b)]
    (e : ℕ ≃ (J→ℤ)) (N : ℕ) (hN : Module.finrank ℤ (lattice b)<N) (a : J→ℝ)
    (χ : SchwartzMap W ℂ) (hχ : HasCompactSupport (χ : W→ℂ))
    (hχs : tsupport (χ : W→ℂ) ⊆ cell b a)
    (ρ L R : ℝ) (hρ : 0≤ρ) (hL : 0<L) (hR : 0≤R)
    (hχρ : tsupport (χ : W→ℂ)⊆closedBall 0 ρ)
    (A : ℝ≥0∞) (hAf : A<∞) (β Γ : ℝ) (hΓ : 0≤Γ) :
    ∃ D : ℝ≥0∞, D<∞ ∧
      ∀ (M : ℝ) (_ : 0<M) (μ : Measure X) [IsFiniteMeasure μ] (_ : μ univ≤1)
      (P : I→X→V) (_ : ∀ i, Measurable (P i)) (T : I→X→W→L[ℝ] V)
      (_ : ∀ i, Measurable (fun p : W × X => T i p.2 p.1))
      (_ : ∀ i ξ, Measurable (fun x => (T i x).adjoint ξ))
      (_ : ∀ i x, ‖T i x‖≤L/M)
      (R' : I→V→ℝ) (_ : ∀ i ξ x, ‖(T i x).adjoint ξ‖≤R' i ξ)
      (_ : ∀ i z, μ.map (P i) (closedBall z M⁻¹)≤
        A*ENNReal.ofReal (M^(-(Module.finrank ℝ V:ℝ)+β/2)))
      (S : Set V) (_ : S⊆closedBall 0 (R*M))
      (σ : Measure W) [IsFiniteMeasure σ]
      (_ : ∀ᵐ u ∂σ, u∈cell b a ∧ χ u=1)
      (p : I→ℝ) (_ : ∀ i, 0≤p i) (_ : ∑ i,p i≤1)
      (Kern : V→W→I→ℂ)
      (_ : ∀ i, Measurable (fun z : V×W => Kern z.1 z.2 i))
      (_ : ∀ ξ u i, ‖Kern ξ u i‖≤1)
      (_ : ∀ᵐ ξ ∂(volume : Measure V).restrict S, ∀ f : I→ℂ,
           (∫ u, ‖applyKernel p (Kern ξ) f u‖^2 ∂σ)≤(Γ*M^(-β))*sigma p f),
      (let ν := (volume : Measure V).restrict S
       ∫⁻ z, ENNReal.ofReal (‖applyKernel p (Kern z.1)
           (fun i => observedTransform μ (fun x => P i x+T i x z.2) 1 z.1) z.2‖^2)
          ∂ν.prod σ) ≤ D*ENNReal.ofReal (M^(-β/2)) := by
  obtain ⟨D,hD,H⟩ := affine_prefix_band_over_prefixes (X:=X) aV b e N hN a χ hχ hχs ρ L R hρ hL hR hχρ A hAf β Γ hΓ
  exact ⟨D,hD,H I⟩

end ConditionalPowers.ActualPrefixBand
