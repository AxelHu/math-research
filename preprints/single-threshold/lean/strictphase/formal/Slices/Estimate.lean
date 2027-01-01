import Slices.Differentiation

/-! # A measurable bound on the whole density for general address measures -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace Slices
open FlagRecovery.Barrier Heights

section Envelope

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
variable (X : Frame I r) (σ : Measure (ℕ → L)) [IsFiniteMeasure σ]

omit [ν.IsAddHaarMeasure] in
lemma count_meas (n : ℕ) :
    Measurable (fun b ↦ count ν (σ.map (position A b X)) n) :=
  (pair_meas (joint hρ hl hA X) σ _).div_const _

omit [ν.IsAddHaarMeasure] in
lemma bill_meas :
    Measurable (fun b ↦ bill ν (σ.map (position A b X))) :=
  Measurable.liminf (count_meas hρ hl hA ν X σ)

theorem average_bill [NoAtoms σ] (hh : ρ < 1/2)
    (hs : Summable (depthCost (fun {n} (w : Word L n) ↦ X.jacobian (matrices A w)) σ))
    (R : ℝ) :
    (∫⁻ b, bill ν (σ.map (position A b X)) ∂window μ R) ≤
      cost μ ν R ρ * ENNReal.ofReal
        (∑' n, depthCost (fun {k} (w : Word L k) ↦ X.jacobian (matrices A w)) σ n) := by
  refine (lintegral_liminf_le (count_meas hρ hl hA ν X σ)).trans ?_
  refine liminf_le_of_frequently_le ?_
  apply Eventually.frequently
  filter_upwards with n
  have hi := projected_pairs hρ hl hA μ ν hh X σ hs R (rad n)
  simp only [count,div_eq_mul_inv,lintegral_mul_const _ (pair_meas (joint hρ hl hA X) σ _)]
  refine (mul_le_mul_left hi _).trans_eq ?_
  rw [mul_assoc (ν _),mul_right_comm (ν _) _ (ν _)⁻¹,
    ENNReal.mul_inv_cancel (size_pos ν n) measure_closedBall_lt_top.ne,one_mul]

end Envelope

section Regular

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

variable (X : Frame I r) (σ : Measure (ℕ → L)) [IsFiniteMeasure σ] [NoAtoms σ]

def sumCost (A : L → InvertibleMatrix I) (X : Frame I r) (σ : Measure (ℕ → L)) :=
  ∑' n, depthCost (fun {k} (w : Word L k) ↦ X.jacobian (matrices A w)) σ n

include hρ hl hA

theorem regular (hh : ρ < 1/2)
    (hs : Summable (depthCost (fun {n} (w : Word L n) ↦ X.jacobian (matrices A w)) σ))
    (R : ℝ) :
    (∀ᵐ b ∂window μ R, (σ.map (position A b X)) ≪ ν) ∧
    (∫⁻ b, ∫⁻ x, ((σ.map (position A b X)).rnDeriv ν x)^2 ∂ν ∂window μ R) ≤
      cost μ ν R ρ * ENNReal.ofReal (sumCost A X σ) := by
  have hi := average_bill hρ hl hA μ ν X σ hh hs R
  have hf := ae_lt_top (bill_meas hρ hl hA ν X σ)
    (ne_top_of_le_ne_top (ENNReal.mul_ne_top (cost_finite μ ν R hh) ENNReal.ofReal_ne_top) hi)
  exact ⟨hf.mono fun _ hb ↦ absolutely ν _ hb.ne,
    (lintegral_mono_ae (hf.mono fun _ hb ↦ square_energy ν _ hb.ne)).trans hi⟩

end Regular

end Slices
end
