import Interaction.Moments

/-! # A common integrable bound for all heights at a fixed frame -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace Interaction
open FlagRecovery.Barrier Heights Slices Recovery
open scoped BoundedContinuousFunction
open Metric

section Series

variable {Ω : Type*} [MeasurableSpace Ω] {π₀ : Measure Ω}
    {f : ℝ → Ω → ℝ} {q α β B M : ℝ}

def sample (f : ℝ → Ω → ℝ) (q α : ℝ) (n : ℕ) (x : Ω) :=
  ENNReal.ofReal (exp (q + α + α*n)) * ENNReal.ofReal (|f n x|^q)

def major (f : ℝ → Ω → ℝ) (q α B : ℝ) (x : Ω) :=
  ENNReal.ofReal (B^q) + ∑' n, sample f q α n x

def fundAt (π₀ : Measure Ω) (q α β B M : ℝ) :=
  ENNReal.ofReal (B^q) * π₀ univ +
    ENNReal.ofReal (exp (q + α) * M) * (1 - ENNReal.ofReal (exp (α-β)))⁻¹

lemma fund_finite [IsFiniteMeasure π₀] (q B M : ℝ) (h : α < β) :
    fundAt π₀ q α β B M ≠ ∞ := by
  have hh := ENNReal.ofReal_lt_one.mpr (exp_lt_one_iff.mpr (sub_neg.mpr h))
  exact ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _),
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hh).ne')⟩

lemma sample_meas (hm : ∀ t, Measurable (f t)) (q α : ℝ) (n : ℕ) :
    Measurable (sample f q α n) := by
  unfold sample
  simp only [← Real.norm_eq_abs]
  exact measurable_const.mul (((hm _).norm.pow_const q).ennreal_ofReal)

lemma major_meas (hm : ∀ t, Measurable (f t)) (q α B : ℝ) :
    Measurable (major f q α B) :=
  measurable_const.add (Measurable.ennreal_tsum (sample_meas hm q α))

lemma cost_at (n : ℕ) (hd : moment π₀ q (f n) ≤ ENNReal.ofReal (M*exp (-β * |(n:ℝ)|))) :
    (∫⁻ x, sample f q α n x ∂π₀) ≤
      ENNReal.ofReal (exp (q + α) * M) * ENNReal.ofReal (exp (α-β)) ^ n := by
  unfold sample
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right hd _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (exp_pos _).le,← ENNReal.ofReal_pow (exp_pos _).le,
    ← ENNReal.ofReal_mul' (by positivity),← exp_nat_mul,abs_of_nonneg (Nat.cast_nonneg n)]
  congr 1
  rw [mul_left_comm,mul_comm (exp (q+α)) M,mul_assoc,← exp_add,← exp_add]
  ring_nf

theorem major_average (hm : ∀ t, Measurable (f t)) (α B : ℝ)
    (hd : ∀ t, moment π₀ q (f t) ≤ ENNReal.ofReal (M*exp (-β * |t|))) :
    (∫⁻ x, major f q α B x ∂π₀) ≤ fundAt π₀ q α β B M := by
  unfold major fundAt
  rw [lintegral_add_left (measurable_const (a := ENNReal.ofReal (B^q))),
    lintegral_const,lintegral_tsum (fun n ↦ (sample_meas hm q α n).aemeasurable)]
  apply add_le_add le_rfl
  refine (ENNReal.tsum_le_tsum fun n ↦ cost_at n (hd n)).trans_eq ?_
  rw [ENNReal.tsum_mul_left,ENNReal.tsum_geometric]

end Series

section Path

variable {Ω : Type*} [MeasurableSpace Ω] {π₀ : Measure Ω}
    {f : ℝ → Ω → ℝ} {q α β B M : ℝ}

omit [MeasurableSpace Ω] in
theorem broad (hq : 1 ≤ q) (ha : 0 ≤ α) (hu : α ≤ 1) (hb : 0 ≤ B) (x : Ω)
    (left : ∀ t : ℝ, |f t x| ≤ exp t * B)
    (right : ∀ t : ℝ, 0 ≤ t → |f t x| ≤ exp 1 * |f ⌊t⌋₊ x|) (t : ℝ) :
    ENNReal.ofReal (exp (α*|t|) * |f t x|^q) ≤ major f q α B x := by
  have hqp := zero_le_one.trans hq
  rcases le_total t 0 with ht|ht
  · refine le_trans ?_ le_self_add
    apply ENNReal.ofReal_le_ofReal
    apply (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (abs_nonneg _) (left t) hqp) (exp_pos _).le).trans
    rw [Real.mul_rpow (exp_pos _).le hb,← exp_mul,← mul_assoc,← exp_add,abs_of_nonpos ht]
    exact mul_le_of_le_one_left (Real.rpow_nonneg hb _)
      (exp_le_one_iff.mpr (by nlinarith only [mul_nonpos_of_nonpos_of_nonneg ht (sub_nonneg.mpr (hu.trans hq))]))
  refine le_trans ?_ (le_add_left (ENNReal.le_tsum
    (f := fun k ↦ sample f q α k x) ⌊t⌋₊))
  rw [sample,← ENNReal.ofReal_mul (exp_pos _).le]
  apply ENNReal.ofReal_le_ofReal
  apply (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (abs_nonneg _) (right t ht) hqp) (exp_pos _).le).trans
  rw [Real.mul_rpow (exp_pos _).le (abs_nonneg _),← exp_mul,← mul_assoc,← exp_add,
    abs_of_nonneg ht]
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr
    (by nlinarith [mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one t).le ha]))
    (Real.rpow_nonneg (abs_nonneg _) _)

variable [IsFiniteMeasure π₀]

theorem path (hm : ∀ t, Measurable (f t)) (hq : 1 ≤ q)
    (ha : 0 ≤ α) (hu : α ≤ 1) (hab : α < β) (hb : 0 ≤ B)
    (hd : ∀ t, moment π₀ q (f t) ≤ ENNReal.ofReal (M*exp (-β * |t|)))
    (left : ∀ᵐ x ∂π₀, ∀ t : ℝ, |f t x| ≤ exp t * B)
    (right : ∀ᵐ x ∂π₀, ∀ t : ℝ, 0 ≤ t → |f t x| ≤ exp 1 * |f ⌊t⌋₊ x|) :
    ∃ Z : Ω → ℝ, Measurable Z ∧ (∀ x, 0 ≤ Z x) ∧
      (∫⁻ x, ENNReal.ofReal (Z x) ∂π₀) ≤ fundAt π₀ q α β B M ∧
      ∀ᵐ x ∂π₀, ∀ t : ℝ, exp (α*|t|) * |f t x|^q ≤ Z x := by
  have hc := major_average hm α B hd
  have hfin := ae_lt_top (major_meas hm q α B) (ne_top_of_le_ne_top
    (fund_finite _ _ _ hab) hc)
  refine ⟨fun x ↦ (major f q α B x).toReal, (major_meas hm _ _ _).ennreal_toReal,
    fun _ ↦ ENNReal.toReal_nonneg,?_,?_⟩
  · exact (lintegral_mono fun _ ↦ ENNReal.ofReal_toReal_le).trans hc
  filter_upwards [hfin,left,right] with x hx hl hr
  intro t
  exact (ENNReal.ofReal_le_iff_le_toReal hx.ne).mp (broad hq ha hu hb x hl hr t)

end Path

section Maximal

open BranchLaw
open RowWalk Address Matrix
variable {I : Type*} [Fintype I] [LinearOrder I] {r : ℕ}
    {L : Type*} [Fintype L] {A : L → InvertibleMatrix I} {ρ : ℝ}
    (hρ : 0 ≤ ρ)
    (hA : ∀ i x, ‖(A i).val.toEuclideanLin x‖ ≤ ρ * ‖x‖)
    {ω τ : ℕ → L} {n : ℕ} {w : Word L n}
open Metric
variable [MeasurableSpace (Space I)] [BorelSpace (Space I)]
    [MeasurableSpace (Space (Fin r))] [BorelSpace (Space (Fin r))]
    (μ : Measure (L → Space I)) [μ.IsAddHaarMeasure]
    (ν : Measure (Space (Fin r))) [ν.IsAddHaarMeasure]
variable [MeasurableSpace L] [MeasurableSingletonClass L]
variable {p : Measure L} [IsProbabilityMeasure p]
    (hp : ∀ i, 0 < p.real {i}) (hh : ρ < 1/2) (hc : CriticalModel p A r)
variable {d : Clock (levels p A r) Prod.snd}
    {σ : ℕ → Frame I r × ℝ → Measure (ℕ → L)}
    (hσ : ∀ m : ℕ, Law (levels p A r) Prod.snd d.M d.D (m:ℝ) (σ m))

def scaleCost (L : Type*) [Fintype L] (ν : Measure (Space (Fin r))) (T ρ k : ℝ) :=
  exp k * room L ν T ρ

def price (p : Measure L) (μ : Measure (L → Space I)) (ν : Measure (Space (Fin r)))
    (T ρ k q α : ℝ) :=
  fundAt (window μ T) q α ((α+1)/2) (scaleCost L ν T ρ k)
    (momentFactor (buffer L ν T ρ k) (constant p μ ν T ρ k) q ((α+1)/2))

omit [BorelSpace (Space I)] [ν.IsAddHaarMeasure] [BorelSpace (Space (Fin r))] [MeasurableSingletonClass L]
    [IsProbabilityMeasure p] [LinearOrder I] in
lemma price_finite (T ρ k q : ℝ) {α : ℝ} (ha : α < 1) :
    price p μ ν T ρ k q α ≠ ∞ := by
  haveI : IsFiniteMeasure (window μ T) := by
    constructor
    rw [window,Measure.restrict_apply_univ]
    exact measure_closedBall_lt_top
  exact fund_finite _ _ _ (show α < (α+1)/2 by linarith)

include hρ hA hp hh hσ

set_option maxHeartbeats 550000 in
theorem maximal (X : Frame I r) (T : ℝ) {q α : ℝ}
    (hq : 1 ≤ q) (ha : 0 ≤ α) (hu : α < 1) :
    ∃ Z : (L → Space I) → ℝ, Measurable Z ∧ (∀ x, 0 ≤ Z x) ∧
      (∫⁻ b, ENNReal.ofReal (Z b) ∂window μ T) ≤ price p μ ν T ρ (reserve d) q α ∧
      ∀ᵐ b ∂window μ T, ∀ t : ℝ,
        exp (α*|t|) * |dropAt ν p A (layersAt ν σ A) X t b|^q ≤ Z b := by
  haveI : IsFiniteMeasure (window μ T) := by
    constructor
    rw [window,Measure.restrict_apply_univ]
    exact measure_closedBall_lt_top
  have H := verified hρ hA μ ν hp hh hσ
  have hm (t : ℝ) : Measurable (dropAt ν p A (layersAt ν σ A) X t) :=
    (defect_meas H X _).ennreal_toReal
  have hn : 0 ≤ scaleCost L ν T ρ (reserve d) :=
    mul_nonneg (exp_pos _).le measureReal_nonneg
  have nn (t b) : 0 ≤ dropAt ν p A (layersAt ν σ A) X t b := ENNReal.toReal_nonneg
  apply path hm hq ha hu.le (show α < (α+1)/2 by linarith) hn
    (fun t ↦ decay hρ hA μ ν hp hh hσ X T t hq (by linarith : (α+1)/2 < 1))
  · filter_upwards [envelope hρ hA μ ν hp hh hσ X T] with b hb
    intro t
    rw [abs_of_nonneg (nn t b)]
    exact (hb t).trans (min_le_right _ _)
  · apply ae_restrict_of_ae
    filter_upwards [integer_bound H hρ (by linarith) hA hp X] with b hb
    intro t ht
    rw [abs_of_nonneg (nn _ _),abs_of_nonneg (nn _ _)]
    exact hb t ht

end Maximal

end Interaction
end
