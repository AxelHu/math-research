import ConditionalPowers.StoppedCutoffs
import ConditionalPowers.WholeCylinderDensity
import ConditionalPowers.SupportedPrefactor
import Mathlib.Tactic

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Metric Topology
open scoped ENNReal NNReal ProbabilityTheory MeasureTheory
namespace ConditionalPowers.SupportedGainData
open TransferStops RawCylinderBand OrdinaryStop SchwartzLowPass CylinderGain
  PhysicalBandDensity StoppedDensityTails NormalizeDensity FibreMeasure FirstGoodCylinders

variable {I : Type*} [Fintype I] [DecidableEq I] {A : I→Type*}
  [∀ i,Nonempty (A i)] [∀ i,Fintype (A i)] [∀ i,MeasurableSpace (A i)] [∀ i,MeasurableSingletonClass (A i)]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [HasBesicovitchCovering X]

omit [SecondCountableTopology X] [HasBesicovitchCovering X] in
theorem ball_data (μ : Measure (Addr A)) [IsFiniteMeasure μ] (F : Addr A→V) (hF : Measurable F)
    (G : Addr A→X) (hG : Measurable G) (d : ∀ i,A i→ℝ) (pad : ∀ i,A i)
    (N : ℕ→I→ℕ) (hN : ∀ (n : ℕ) i x,(n:ℝ)≤elapsed (d i) x (N n i))
    (φ : SchwartzMap V ℝ) (hone : ∫ x,φ x=1) (ε δ : ℝ) (hε : 0<ε) (hδ : δ≤ε/(2+2*ε))
    (hg : HasGain μ F d pad φ δ) (D : ℝ) (hD : 0<D) (hd : ∀ i e,d i e≤D)
    (W : Set (Addr A)) (hW : MeasurableSet W) (hFull : ∀ᵐ x ∂μ,x∈W) (C : ℝ)
    (hDiam : ∀ (n : ℕ), ∀ x∈W, ∀ v∈W, read d (fun _ => (n:ℝ)) (N n) (hN n) pad x =
      read d (fun _ => (n:ℝ)) (N n) (hN n) pad v → dist (G v) (G x) ≤ C*Real.exp (-(n:ℝ))) :
    ∀ᵐ y ∂μ.map F,
      ∃ (S : ℕ→Set (Addr A)) (D' : ℝ), 0<D' ∧
      (∀ᵐ x ∂condDistrib id F μ y,x∈⋃ m,S m) ∧
      ∀ m z, ∀ᶠ n : ℕ in atTop,
        (((condDistrib id F μ y).restrict (S m)).map G).real (ball z (Real.exp (-(n:ℝ)))) ≤
        D'*Real.exp (((Module.finrank ℝ V:ℝ)*(1+ε))*n)*(μ.map G).real (ball z ((1+C)*Real.exp (-(n:ℝ)))) := by
  classical
  let cell (n : ℕ) := read d (fun _ => (n:ℝ)) (N n) (hN n) pad
  let ν (n : ℕ) (w : Words A (N n)) := restrictedObs μ F (cell n) w
  letI (n : ℕ) (w : Words A (N n)) : IsFiniteMeasure (ν n w) := by dsimp [ν,restrictedObs]; infer_instance
  have hcell (n : ℕ) (w : Words A (N n)) : MeasurableSet {x | cell n x=w} :=
    (measurable_read _ _ _ _ _) (measurableSet_singleton w)
  have hm (n : ℕ) (w : Words A (N n)) : ν n w univ = μ {x | cell n x=w} := by
    simp only [ν,restrictedObs,Measure.map_apply hF MeasurableSet.univ,preimage_univ,
      Measure.restrict_apply_univ]
    rfl
  let p (n : ℕ) (w : Words A (N n)) := (ν n w univ).toNNReal
  have hp (n : ℕ) (w : Words A (N n)) : (p n w:ℝ≥0∞)=ν n w univ :=
    ENNReal.coe_toNNReal (measure_ne_top _ _)
  obtain ⟨j₀,B,hB,hl,hmax,ht⟩ := StoppedCutoffs.data μ F hF d pad N hN φ hone ε δ hε hδ hg
  let s := (Module.finrank ℝ V:ℝ)*(1+ε)
  let m := μ.map F
  obtain ⟨g,hgLaw,_,_,_⟩ := WholeCylinderDensity.whole μ F hF d pad D hD hd φ hone δ hg
  let ρ (y : V) := m.rnDeriv volume y
  have hAC : m ≪ volume := by change μ.map F ≪ volume; rw [hgLaw]; exact withDensity_absolutelyContinuous _ _
  have hLaw : m=volume.withDensity ρ := (Measure.withDensity_rnDeriv_eq _ _ hAC).symm
  have hTail := SupportedPrefactor.from_tail μ F hF G hG volume ρ (Measure.measurable_rnDeriv _ _)
    hLaw (fun n => Words A (N n)) cell hcell (fun n w => density (ν n w))
    (fun n w => low φ ((2:ℝ)^(cutoffIndex ε j₀ n)) (ν n w)) (fun n w => measurable_density _)
    p (fun n => B*Real.exp (s*n)/2) s C B hB (fun n w => (hm n w).symm.trans (hp n w).symm)
    (fun _ => by linarith only) (fun n w y => by linarith only [hmax n w y])
    (fun n w => (hl n w).trans (by rw [hp])) (by simpa only [hp] using ht) W hW hFull hDiam
  exact hTail

#print axioms ball_data
end ConditionalPowers.SupportedGainData
