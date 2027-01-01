import Slices.Estimate
import Mathlib.Analysis.PSeries

/-! # One set of parameters for all integer heights -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace Slices
open FlagRecovery.Barrier Heights

section Series

def toll (n : ℕ) := ENNReal.ofReal (((n:ℝ)+1)^2 * exp n)

lemma toll_ne (n : ℕ) : toll n ≠ 0 := by unfold toll; positivity

lemma weight_sum : Summable (fun n : ℕ ↦ 1 / ((n:ℝ)+1)^2) := by
  have hu := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
  simpa only [Nat.cast_add,Nat.cast_one] using hu

lemma compensate (n : ℕ) :
    ENNReal.ofReal (exp n) / toll n = ENNReal.ofReal (1 / ((n:ℝ)+1)^2) := by
  rw [toll,← ENNReal.ofReal_div_of_pos (by positivity)]
  congr 1
  field_simp

variable {P : Type*} [MeasurableSpace P] {μ : Measure P}

theorem simultaneous_bound {f : ℕ → P → ℝ≥0∞} {C : ℝ≥0∞}
    (hf : ∀ n, Measurable (f n)) (hc : C ≠ ∞)
    (hi : ∀ n : ℕ, (∫⁻ p, f n p ∂μ) ≤ C * ENNReal.ofReal (exp n)) :
    ∀ᵐ p ∂μ, ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ n, f n p ≤ K * toll n := by
  let g := fun n p ↦ f n p / toll n
  have hg (n) : Measurable (g n) := (hf n).div_const _
  have ht : (∫⁻ p, ∑' n, g n p ∂μ) ≠ ∞ := by
    rw [lintegral_tsum (fun n ↦ (hg n).aemeasurable)]
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hc (ENNReal.ofReal_ne_top
      (r := ∑' n : ℕ, 1 / ((n:ℝ)+1)^2))) ?_
    rw [ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) weight_sum,
      ← ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro n
    simp only [g,div_eq_mul_inv,lintegral_mul_const _ (hf n)]
    refine (mul_le_mul_left (hi n) _).trans_eq ?_
    rw [mul_assoc]
    exact congrArg (C * ·) (compensate n)
  filter_upwards [ae_lt_top (Measurable.ennreal_tsum hg) ht] with p hp
  exact ⟨_,hp.ne,fun n ↦ (ENNReal.div_le_iff (toll_ne n) ENNReal.ofReal_ne_top).mp
    (ENNReal.le_tsum (f := fun k ↦ g k p) n)⟩

end Series

section Parameters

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
variable {c : ℝ} {σ : ℕ → Measure (ℕ → L)} {X : Frame I r}
    (budget : Budget (fun {n} (w : Word L n) ↦ X.jacobian (matrices A w)) σ c)
    (diffuse : ∀ m, NoAtoms (σ m)) (hh : ρ < 1/2)

def project (A : L → InvertibleMatrix I) (X : Frame I r) (σ : ℕ → Measure (ℕ → L))
    (b : L → Space I) (m : ℕ) := (σ m).map (position A b X)

include hρ hl hA hh budget diffuse

theorem height_bill (R : ℝ) (m : ℕ) :
    (∫⁻ b, bill ν (project A X σ b m) ∂window μ R) ≤
      cost μ ν R ρ * ENNReal.ofReal c * ENNReal.ofReal (exp m) := by
  haveI := budget.finite m
  haveI := diffuse m
  have hi := average_bill hρ hl hA μ ν X (σ m) hh (budget.summable m) R
  rw [mul_assoc,← ENNReal.ofReal_mul budget.positive.le]
  exact hi.trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal (budget.bound m)) _)

theorem height_average (R : ℝ) (m : ℕ) :
    Measurable (fun z : (L → Space I) × Space (Fin r) ↦ density ν (project A X σ z.1 m) z.2) ∧
    (∫⁻ b, ∫⁻ x, density ν (project A X σ b m) x ^ 2 ∂ν ∂window μ R) ≤
      cost μ ν R ρ * ENNReal.ofReal c * ENNReal.ofReal (exp m) := by
  haveI := budget.finite m
  refine ⟨measurable_version ν (joint hρ hl hA X) (σ m),?_⟩
  exact (lintegral_mono (fun b ↦ energy_le ν ((σ m).map (position A b X)))).trans
    (height_bill hρ hl hA μ ν budget diffuse hh R m)

theorem all_heights :
    ∀ᵐ b ∂μ, ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ m, bill ν (project A X σ b m) ≤ K * toll m := by
  haveI := budget.finite
  have hr (R : ℕ) :
      ∀ᵐ b ∂window μ R, ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ m, bill ν (project A X σ b m) ≤ K * toll m :=
    simultaneous_bound (f := fun m b ↦ bill ν (project A X σ b m))
      (fun m ↦ bill_meas hρ hl hA ν X (σ m))
      (ENNReal.mul_ne_top (cost_finite μ ν R hh) ENNReal.ofReal_ne_top)
      (height_bill hρ hl hA μ ν budget diffuse hh R)
  filter_upwards [ae_all_iff.mpr (fun R ↦ (ae_restrict_iff' measurableSet_closedBall).mp (hr R))]
    with b hb
  obtain ⟨R,hR⟩ := exists_nat_ge (dist b 0)
  exact hb R (mem_closedBall.mpr hR)

end Parameters

end Slices
end
