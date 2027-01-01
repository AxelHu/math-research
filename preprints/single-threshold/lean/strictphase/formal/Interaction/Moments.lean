import Interaction.Tail
import Interaction.Modulation

/-! # Real moment estimates at every rate below one -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace Interaction
open FlagRecovery.Barrier Heights Slices Recovery
open scoped BoundedContinuousFunction
open Metric

section Absorb

variable {Ω : Type*} [MeasurableSpace Ω] {π₀ : Measure Ω}
    {f : Ω → ℝ} {u c a q : ℝ}

lemma absorb {t B p : ℝ} (ht : 0 ≤ t) (hb : 0 ≤ B) (hp : 0 < p)
    (hq : 0 < q) : (t+B)^p ≤ (B + p/q)^p * exp (q*t) := by
  let u := q*t/p
  have hu : 0 ≤ u := by unfold u; positivity
  have hmul : (p/q)*u = t := by unfold u; field_simp
  have he : t+B ≤ (B+p/q)*exp u := by
    calc
      _ ≤ (B+p/q)*(u+1) := by nlinarith [mul_nonneg hb hu,div_pos hp hq]
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_one_le_exp _) (by positivity)
  have hv := Real.rpow_le_rpow (by positivity) he hp.le
  rw [Real.mul_rpow (by positivity) (exp_pos _).le,← exp_mul,show u*p=q*t by
    exact div_mul_cancel₀ _ hp.ne'] at hv
  exact hv

lemma absorb_zero {t p : ℝ} (ht : 0 ≤ t) (hp : 0 < p) (hq : 0 < q) :
    t^p ≤ (p/q)^p * exp (q*t) := by
  simpa only [zero_add,add_zero] using absorb ht le_rfl hp hq

def moment (π₀ : Measure Ω) (p : ℝ) (f : Ω → ℝ) :=
  ∫⁻ x, ENNReal.ofReal (|f x| ^ p) ∂π₀

theorem from_laplace {B : ℝ≥0∞} {p : ℝ} (hp : 0 < p) (hq : 0 < q)
    (he : (∫⁻ x, ENNReal.ofReal (exp (q * |f x|)) ∂π₀) ≤ B) :
    moment π₀ p f ≤ ENNReal.ofReal ((p/q)^p) * B := by
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal ((p/q)^p) *
        ENNReal.ofReal (exp (q * |f x|)) ∂π₀ := by
      apply lintegral_mono
      intro x
      dsimp only
      rw [← ENNReal.ofReal_mul' (exp_pos _).le]
      exact ENNReal.ofReal_le_ofReal (absorb_zero (abs_nonneg _) hp hq)
    _ ≤ _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact mul_le_mul_right he _

lemma lp_from_moment {p : ℝ} (hp : 0 < p) :
    eLpNorm f (ENNReal.ofReal p) π₀ = (moment π₀ p f) ^ (1/p) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp.le]
  simp only [Real.enorm_eq_ofReal_abs,ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le,moment]

end Absorb

section Moment

variable {Ω : Type*} [MeasurableSpace Ω] {π₀ : Measure Ω}
    {f : Ω → ℝ} {u c a q : ℝ}

def momentFactor (B C q α : ℝ) := C * (B + (q+1)/(1-α))^(q+1)

lemma interpolation (hq : 1 ≤ q)
    (hf : ∀ᵐ x ∂π₀, |f x| ≤ a) :
    moment π₀ q f ≤ ENNReal.ofReal (a^(q-1)) *
      ∫⁻ x, ENNReal.ofReal |f x| ∂π₀ := by
  unfold moment
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [hf] with x hx
  rw [← ENNReal.ofReal_mul' (abs_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (abs_nonneg _) hx (sub_nonneg.mpr hq)) (abs_nonneg _))
  simpa only [sub_add_cancel,Real.rpow_one] using
    (Real.rpow_add_of_nonneg (abs_nonneg (f x)) (sub_nonneg.mpr hq) (by norm_num : (0:ℝ) ≤ 1)).le

theorem exponential_decay {B C t α : ℝ} (hb : 0 ≤ B) (hc : 0 ≤ C)
    (hq : 1 ≤ q) (hu : α < 1)
    (hf : ∀ᵐ x ∂π₀, |f x| ≤ |t| + B)
    (hi : (∫⁻ x, ENNReal.ofReal |f x| ∂π₀) ≤ ENNReal.ofReal (exp (-|t|) * (C * (|t|+B)^2))) :
    moment π₀ q f ≤ ENNReal.ofReal (momentFactor B C q α * exp (-α*|t|)) := by
  have hv : 0 ≤ |t| + B := by positivity
  refine (interpolation hq hf).trans ((mul_le_mul_right hi _).trans ?_)
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = C * exp (-|t|) * (|t|+B)^(q+1) := by
      rw [show q+1=q-1+(2:ℝ) by ring,
        Real.rpow_add_of_nonneg hv (sub_nonneg.mpr hq) (by norm_num),
        Real.rpow_two]
      ring
    _ ≤ C * exp (-|t|) *
        ((B + (q+1)/(1-α))^(q+1) * exp ((1-α)*|t|)) :=
      mul_le_mul_of_nonneg_left (absorb (abs_nonneg t) hb (by linarith) (by linarith))
        (by positivity)
    _ = _ := by
      rw [momentFactor,show -α*|t| = -|t| + (1-α)*|t| by ring,exp_add]
      ring

end Moment

section Clocks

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

include hρ hA hp hh hσ

theorem decay (X : Frame I r) (T t : ℝ) {q α : ℝ} (hq : 1 ≤ q) (hu : α < 1) :
    moment (window μ T) q (dropAt ν p A (layersAt ν σ A) X t) ≤
      ENNReal.ofReal (momentFactor (buffer L ν T ρ (reserve d))
        (constant p μ ν T ρ (reserve d)) q α * exp (-α * |t|)) := by
  have H := verified hρ hA μ ν hp hh hσ
  have hv : 1 ≤ buffer L ν T ρ (reserve d) := buffer_one ν T ρ (reserve_nn d)
  apply exponential_decay (zero_le_one.trans hv) (constant_nn μ ν T ρ _) hq hu
  · filter_upwards [envelope hρ hA μ ν hp hh hσ X T] with b hb
    rw [abs_of_nonneg (show 0 ≤ dropAt ν p A (layersAt ν σ A) X t b from
      ENNReal.toReal_nonneg)]
    unfold buffer
    have ht : max t 0 ≤ |t| := max_le (le_abs_self _) (abs_nonneg _)
    linarith only [ht,(hb t).trans (min_le_left _ _)]
  refine le_trans ?_ (first_moment hρ hA μ ν hp hh hσ X T t)
  apply le_of_eq
  apply lintegral_congr
  intro b
  change ENNReal.ofReal |(defect ν p A (layersAt ν σ A) X (exp t) b).toReal| = _
  rw [abs_of_nonneg ENNReal.toReal_nonneg,ENNReal.ofReal_toReal
    (defect_finite H hρ (by linarith) hA _ _ _)]

theorem finite_moment (X : Frame I r) (T : ℝ) {t : ℝ} (ht : 0 ≤ t) {D : ℝ}
    (hd : |correction p A X| ≤ D) {q : ℝ} (hq : 0 < q) :
    moment (window μ T) q (residual ν p A (layersAt ν σ A) X t) ≤
      ENNReal.ofReal ((q/(1/2))^q) *
        laplaceBudget (window μ T) (allowance L ν T ρ (reserve d) D)
          (tailCost μ ν T ρ (limitCost d)) (1/2) :=
  from_laplace hq (by norm_num) (centered hρ hA μ ν hp hh hσ X T ht hd (by norm_num))

end Clocks

end Interaction
end
