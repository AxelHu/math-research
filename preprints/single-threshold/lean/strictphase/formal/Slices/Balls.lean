import Slices.Pairs
import Slices.Translations

/-! # The averaged pair count at every positive radius -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace Slices
open FlagRecovery.Barrier Heights

section Correlation

open Metric
variable {P Ω F : Type*} [MeasurableSpace P] [MeasurableSpace Ω]
    [MetricSpace F] [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    {Y : P → Ω → F} (hY : Measurable (Function.uncurry Y))
    (σ : Measure Ω) [IsFiniteMeasure σ]

def hits (Y : P → Ω → F) (ε : ℝ) :=
  {z : P × (Ω × Ω) | dist (Y z.1 z.2.1) (Y z.1 z.2.2) ≤ ε}

def pairs (B : Measure F) (ε : ℝ) := (B.prod B) {x | dist x.1 x.2 ≤ ε}

lemma balls (B : Measure F) [IsFiniteMeasure B] (ε : ℝ) :
    pairs B ε = ∫⁻ x, B (closedBall x ε) ∂B := by
  have ht : MeasurableSet {x : F × F | dist x.1 x.2 ≤ ε} :=
    measurableSet_le (measurable_fst.dist measurable_snd) measurable_const
  rw [pairs,Measure.prod_apply ht]
  apply lintegral_congr
  intro x
  congr 1
  ext y
  simp [Metric.mem_closedBall,dist_comm]

include hY

lemma hits_meas (ε : ℝ) : MeasurableSet (hits Y ε) :=
  measurableSet_le ((hY.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).dist
    (hY.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))) measurable_const

lemma pairs_map (p : P) (ε : ℝ) :
    pairs (σ.map (Y p)) ε = (σ.prod σ) (Prod.mk p ⁻¹' hits Y ε) := by
  have hh : Measurable (Y p) := hY.comp measurable_prodMk_left
  have ht : MeasurableSet {x : F × F | dist x.1 x.2 ≤ ε} :=
    measurableSet_le (measurable_fst.dist measurable_snd) measurable_const
  rw [pairs,Measure.map_prod_map σ σ hh hh,Measure.map_apply (hh.prodMap hh) ht]
  rfl

lemma pair_meas (ε : ℝ) : Measurable (fun p ↦ pairs (σ.map (Y p)) ε) := by
  simp only [pairs_map hY]
  exact measurable_measure_prodMk_left (hits_meas hY ε)

theorem average_pairs (π₀ : Measure P) [SFinite π₀] (ε : ℝ) :
    (∫⁻ p, pairs (σ.map (Y p)) ε ∂π₀) =
      ∫⁻ z, π₀ {p | dist (Y p z.1) (Y p z.2) ≤ ε} ∂σ.prod σ := by
  simp only [pairs_map hY]
  rw [← Measure.prod_apply (hits_meas hY _),Measure.prod_apply_symm (hits_meas hY _)]
  rfl

end Correlation

section Average

open RowWalk Address Matrix
variable {I : Type*} [Fintype I] [LinearOrder I] {r : ℕ}
    {L : Type*} [Fintype L] {A : L → InvertibleMatrix I} {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hl : ρ < 1)
    (hA : ∀ i x, ‖(A i).val.toEuclideanLin x‖ ≤ ρ * ‖x‖)
    {ω τ : ℕ → L} {n : ℕ} {w : Word L n}
open Metric
variable [MeasurableSpace (Space I)] [BorelSpace (Space I)]
    [MeasurableSpace (Space (Fin r))] [BorelSpace (Space (Fin r))]
    (μ : Measure (L → Space I)) [μ.IsAddHaarMeasure]
    (ν : Measure (Space (Fin r))) [ν.IsAddHaarMeasure]
variable [MeasurableSpace L] [MeasurableSingletonClass L]

include hρ hl hA

theorem projected_pairs (hh : ρ < 1/2) (X : Frame I r)
    (σ : Measure (ℕ → L)) [IsFiniteMeasure σ] [NoAtoms σ]
    (hs : Summable (depthCost (fun {n} (w : Word L n) ↦ X.jacobian (matrices A w)) σ))
    (R ε : ℝ) :
    (∫⁻ b, pairs (σ.map (position A b X)) ε ∂window μ R) ≤
      (ν (closedBall 0 ε) * cost μ ν R ρ) * ENNReal.ofReal
        (∑' n, depthCost (fun {k} (v : Word L k) ↦ X.jacobian (matrices A v)) σ n) := by
  rw [average_pairs (joint hρ hl hA X)]
  exact charge_energy σ _ _ (fun w ↦ X.jacobian_pos _) hs
    (fun h₁ h₂ hn ↦ tube hρ hl hA μ ν hh h₁ h₂ hn X R ε)

end Average

end Slices
end
