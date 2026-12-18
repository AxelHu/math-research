import ConditionalPowers.TorusCharacter
import ConditionalPowers.TorusCell
import ConditionalPowers.LatticeModes
import ConditionalPowers.CutBandEnergy

/-! From a genuine multivariable Schwartz cutoff to the actual
unit-torus Fourier series, including coefficient identification
and convergence on its values in parameter space. -/
noncomputable section
set_option maxHeartbeats 1000000
namespace ConditionalPowers.ActualTorusSeries
open Set Function MeasureTheory UnitAddTorus LatticePeriodization TorusChart TorusCharacter
  TorusCell LatticeFourier LatticeModes
open scoped FourierTransform Topology
variable {W I : Type*} [Fintype I] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]

omit [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] in
theorem mode_mem_lattice (b : OrthonormalBasis I ℝ W) (n : I→ℤ) : mode b n∈lattice b := by
  rw [lattice,b.toBasis.mem_span_iff_repr_mem ℤ (mode b n)]
  intro i
  refine ⟨n i,?_⟩
  rw [← Module.Basis.equivFun_apply,mode,LinearEquiv.apply_symm_apply]
  rfl

def modeL (b : OrthonormalBasis I ℝ W) (n : I→ℤ) : lattice b :=
  ⟨mode b n,mode_mem_lattice b n⟩

omit [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] in
theorem modeL_injective (b : OrthonormalBasis I ℝ W) : Injective (modeL b) := by
  intro n m h
  have E := congrArg (fun z : lattice b => b.toBasis.equivFun (z:W)) h
  funext i
  have H := congrFun E i
  change b.toBasis.equivFun (b.toBasis.equivFun.symm (fun j => (n j:ℝ))) i =
    b.toBasis.equivFun (b.toBasis.equivFun.symm (fun j => (m j:ℝ))) i at H
  simp only [LinearEquiv.apply_symm_apply] at H
  exact_mod_cast H

theorem chart_coefficient (b : OrthonormalBasis I ℝ W) [Countable (lattice b)]
    (g : SchwartzMap W ℂ) (F : C(UnitAddTorus I,ℂ))
    (hF : ∀ x, F (chart b x)=periodize (lattice b) g x) (n : I→ℤ) :
    mFourierCoeff F n = 𝓕 (g : W→ℂ) (mode b n) := by
  let a : I→ℝ := fun _ => 0
  let U := {z : I→ℝ | ∀ i, z i∈Ioc (a i) (a i+1)}
  let v (z : I→ℝ) : ℂ :=
    mFourier (-n) (fun i => (z i : UnitAddCircle)) • F (fun i => (z i : UnitAddCircle))
  have hE : MeasurableEmbedding b.toBasis.equivFun :=
    b.toBasis.equivFun.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
  calc
    _ = ∫ z in U,v z := mFourierCoeff_eq_integral F n a
    _ = ∫ x in cell b a,v (b.toBasis.equivFun x) :=
      ((coord_measurePreserving b).setIntegral_preimage_emb hE v U).symm
    _ = ∫ x in cell b a, GaussianPairs.wave (mode b n) x * periodize (lattice b) g x := by
      apply integral_congr_ae
      filter_upwards with x
      change mFourier (-n) (chart b x) • F (chart b x) = _
      rw [mFourier_chart,hF,smul_eq_mul]
    _ = _ := periodized_coefficient (lattice b) _ (ioc_fundamental b a) g _ (mode_annihilator b n)

/-- Full identification and absolute, pointwise reconstruction of
the actual periodized cutoff on the coordinate torus. -/
theorem actual_torus_reconstruction (b : OrthonormalBasis I ℝ W)
    [DiscreteTopology (lattice b)] [Countable (lattice b)] (g : SchwartzMap W ℂ)
    (hg : HasCompactSupport (g : W→ℂ)) (N : ℕ) (hN : Module.finrank ℤ (lattice b)<N) :
    ∃ F : C(UnitAddTorus I,ℂ),
      (∀ x, F (chart b x)=periodize (lattice b) g x) ∧
      (∀ n, mFourierCoeff F n=𝓕 (g : W→ℂ) (mode b n)) ∧
      ∀ x : W, HasSum (fun n => (𝓕 (g : W→ℂ) (mode b n))*mFourier n (chart b x))
        (periodize (lattice b) g x) := by
  obtain ⟨F,hF⟩ := exists_periodizedTorus b g g.continuous hg
  have hC := chart_coefficient b g F hF
  have s₀ : Summable (fun p : lattice b => 𝓕 (g : W→ℂ) (p:W)) :=
    schwartz_lattice_coefficients g (lattice b) N hN
  have s₁ : Summable (fun n : I→ℤ => 𝓕 (g : W→ℂ) ((modeL b n : lattice b):W)) :=
    s₀.comp_injective (modeL_injective b)
  have sF : Summable (mFourierCoeff F) :=
    s₁.congr (fun n => (hC n).symm)
  refine ⟨F,hF,hC,?_⟩
  intro x
  simpa only [hC,hF,smul_eq_mul] using hasSum_mFourier_series_apply_of_summable sF (chart b x)

/-- If the cutoff is supported in one fundamental cell, the series
recovers the unperiodized amplitude itself on the allowed parameters. -/
theorem supported_torus_series (b : OrthonormalBasis I ℝ W)
    [DiscreteTopology (lattice b)] [Countable (lattice b)] (g : SchwartzMap W ℂ)
    (hg : HasCompactSupport (g : W→ℂ)) (N : ℕ) (hN : Module.finrank ℤ (lattice b)<N)
    (a : I→ℝ) (hs : tsupport (g : W→ℂ) ⊆ cell b a)
    (x : W) (hx : x∈cell b a) :
    HasSum (fun n => (𝓕 (g : W→ℂ) (mode b n))*mFourier n (chart b x)) (g x) := by
  obtain ⟨F,_,_,H⟩ := actual_torus_reconstruction b g hg N hN
  have e : periodize (lattice b) g x=g x :=
    periodize_agrees (lattice b) g x (fun z hz =>
      image_eq_zero_of_notMem_tsupport (fun h => hz (cell_no_overlap b a x hx z (hs h))))
  rw [← e]
  exact H x

variable {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- At every allowed parameter in the reference cell the certified
series equals the true, uncut affine Fourier amplitude. -/
theorem actual_affine_parameter_series (b : OrthonormalBasis I ℝ W)
    [DiscreteTopology (lattice b)] [Countable (lattice b)] (N : ℕ)
    (hN : Module.finrank ℤ (lattice b)<N) (a : I→ℝ)
    (χ : SchwartzMap W ℂ) (hχ : HasCompactSupport (χ : W→ℂ))
    (hχs : tsupport (χ : W→ℂ) ⊆ cell b a) (u : W) (hu : u∈cell b a) (hχu : χ u=1)
    (μ : Measure X) [IsFiniteMeasure μ] (P : X→V) (hP : Measurable P) (T : X→W→L[ℝ] V)
    (ξ : V) (hT : Measurable (fun x => (T x).adjoint ξ))
    (R : ℝ) (hTb : ∀ x, ‖(T x).adjoint ξ‖≤R) :
    HasSum (fun n => (𝓕
        (CutAmplitude.cutSchwartz μ P hP T ξ hT R hTb χ hχ : W→ℂ)
        (mode b n))*mFourier n (chart b u))
      (ObservedGaussian.observedTransform μ (fun x => P x+T x u) 1 ξ) := by
  let g := CutAmplitude.cutSchwartz μ P hP T ξ hT R hTb χ hχ
  have hS := CutBandEnergy.cut_support μ P hP T ξ hT R hTb χ hχ
  have hg : HasCompactSupport (g : W→ℂ) := by
    change HasCompactSupport (fun z => χ z * ObservedGaussian.observedTransform μ (fun x => P x+T x z) 1 ξ)
    exact hχ.mul_right
  have h := supported_torus_series b g hg N hN a (hS.trans hχs) u hu
  have e : g u = ObservedGaussian.observedTransform μ (fun x => P x+T x u) 1 ξ := by
    change χ u * ObservedGaussian.observedTransform μ (fun x => P x+T x u) 1 ξ = _
    rw [hχu,one_mul]
  rw [e] at h
  exact h

end ConditionalPowers.ActualTorusSeries
