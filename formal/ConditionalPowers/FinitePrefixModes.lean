import ConditionalPowers.ActualTorusSeries
import ConditionalPowers.BandGain

/-! A true finite stopped-prefix cell has the actual parameter mode
series needed by the transverse estimate. The finite prefix weights
are kept unchanged. -/
noncomputable section
namespace ConditionalPowers.FinitePrefixModes
open MeasureTheory Set Filter UnitAddTorus TorusChart TorusCharacter ActualTorusSeries
  CutAmplitude ObservedGaussian BandModes OperatorDecay
open scoped FourierTransform Topology
variable {X V W J I : Type*} [MeasurableSpace X] [Fintype J] [Fintype I]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W]

theorem affine_prefix_mode_limit
    (b : OrthonormalBasis J ℝ W) [DiscreteTopology (lattice b)] [Countable (lattice b)]
    (e : ℕ ≃ (J→ℤ)) (N : ℕ) (hN : Module.finrank ℤ (lattice b)<N) (a : J→ℝ)
    (χ : SchwartzMap W ℂ) (hχ : HasCompactSupport (χ : W→ℂ))
    (hχs : tsupport (χ : W→ℂ) ⊆ TorusCell.cell b a) (u : W) (hu : u∈TorusCell.cell b a) (hχu : χ u=1)
    (μ : Measure X) [IsFiniteMeasure μ] (P : I→X→V) (hP : ∀ i, Measurable (P i))
    (T : I→X→W→L[ℝ] V) (ξ : V)
    (hT : ∀ i, Measurable (fun x => (T i x).adjoint ξ))
    (R : I→ℝ) (hTb : ∀ i x, ‖(T i x).adjoint ξ‖≤R i)
    (p : I→ℝ) (K : I→ℂ) :
    Tendsto (fun m : ℕ => ∑ k∈Finset.range m,
      mFourier (e k) (chart b u) *
        applyKernel p (fun (_ : Unit) i => K i)
          (fun i => 𝓕 (cutSchwartz μ (P i) (hP i) (T i) ξ (hT i) (R i) (hTb i) χ hχ : W→ℂ)
            (mode b (e k))) ()) atTop
      (𝓝 (∑ i, (p i : ℂ)*K i*observedTransform μ (fun x => P i x+T i x u) 1 ξ)) := by
  let c (i : I) (k : ℕ) := 𝓕
    (cutSchwartz μ (P i) (hP i) (T i) ξ (hT i) (R i) (hTb i) χ hχ : W→ℂ) (mode b (e k))
  let C (k : ℕ) := mFourier (e k) (chart b u)
  let f (i : I) := observedTransform μ (fun x => P i x+T i x u) 1 ξ
  have h (i : I) : HasSum (fun k : ℕ => c i k*C k) (f i) :=
    e.hasSum_iff.mpr (actual_affine_parameter_series b N hN a χ hχ hχs u hu hχu
      μ (P i) (hP i) (T i) ξ (hT i) (R i) (hTb i))
  have hm (i : I) : Tendsto (fun m : ℕ => ∑ k∈Finset.range m,
      (p i : ℂ)*K i*(c i k*C k)) atTop (𝓝 ((p i:ℂ)*K i*f i)) :=
    ((h i).mul_left ((p i:ℂ)*K i)).tendsto_sum_nat
  have H := tendsto_finset_sum Finset.univ (fun i (_ : i∈Finset.univ) => hm i)
  convert H using 1
  funext m
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  change C k*(∑ i, (p i:ℂ)*K i*c i k) = ∑ i, (p i:ℂ)*K i*(c i k*C k)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  ring

end ConditionalPowers.FinitePrefixModes
