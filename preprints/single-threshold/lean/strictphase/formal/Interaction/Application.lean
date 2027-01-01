import Interaction.Maximal
import Interaction.Continuity

/-! # All truncation estimates under the critical matrix hypotheses -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace Interaction
open FlagRecovery.Barrier Heights Slices Recovery
open scoped BoundedContinuousFunction
open Metric

section Conclusions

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

structure Truncations (p : Measure L) [IsProbabilityMeasure p]
    (A : L → InvertibleMatrix I) (ρ : ℝ)
    (μ : Measure (L → Space I)) (ν : Measure (Space (Fin r)))
    (G : Frame I r → (L → Space I) → ℕ → Space (Fin r) → ℝ≥0∞) (k V D : ℝ) : Prop where
  profiles : Profiles p A ρ μ ν G
  reserve_nonneg : 0 ≤ k
  uniform : ∀ X : Frame I r, |correction p A X| ≤ D
  bounds : ∀ X : Frame I r, ∀ᵐ b ∂μ, ∀ R : ℝ, 0 ≤ R →
    defect ν p A G X R b = charge ν R (pieces p A G X b) ∧
    clip ν G X R b + defect ν p A G X R b = incoming ν p A G X R b
  centred : ∀ X : Frame I r, ∀ᵐ b ∂μ, ∀ t : ℝ,
    dropAt ν p A G X t b =
      (∑ i, p.real {i} * curve ν G (update A X i) (t + rise p A X i) b) -
        curve ν G X t b ∧
    residual ν p A G X t b =
      (∑ i, p.real {i} * residual ν p A G (update A X i) (t + rise p A X i) b) -
        dropAt ν p A G X t b
  decreasing : ∀ X : Frame I r, ∀ᵐ b ∂μ, ∀ s t : ℝ, s ≤ t →
    dropAt ν p A G X t b ≤ exp (t-s) * dropAt ν p A G X s b
  layer : ∀ X : Frame I r, ∀ {m : ℕ}, 0 < m → ∀ T t : ℝ,
    (∫⁻ b, defect ν p A G X (exp t) b ∂window μ T) ≤
      ENNReal.ofReal (exp (-t) * (mixingCost p μ ν T ρ * (m+k)^2) +
        exp (t-m) * (exp k * sizeCost μ ν T ρ))
  growth : ∀ (X : Frame I r) (T : ℝ),
    let B := buffer L ν T ρ k
    let U := fun t ↦ residual ν p A G X t
    let F := fun t ↦ dropAt ν p A G X t
    ∀ᵐ b ∂window μ T, ∀ s : ℝ,
      |U s b| ≤ |s| + B + |correction p A X| ∧
      ∀ t : ℝ, s ≤ t → t-s ≤ 1 →
        |U t b - U s b| ≤ (exp 1 * (|s|+B) + 1) * (t-s) ∧
        |F t b - F s b| ≤ exp 1 * (|s|+B) * (t-s)
  exponential : ∀ (X : Frame I r) (T : ℝ) {t : ℝ}, 0 ≤ t → ∀ {q : ℝ}, 0 ≤ q →
    (∫⁻ b, ENNReal.ofReal (exp (q * |residual ν p A G X t b|)) ∂window μ T) ≤
      laplaceBudget (window μ T) (allowance L ν T ρ k D) (tailCost μ ν T ρ V) q
  powers : ∀ (X : Frame I r) (T t : ℝ) {q α : ℝ}, 1 ≤ q → α < 1 →
    moment (window μ T) q (dropAt ν p A G X t) ≤
      ENNReal.ofReal (momentFactor (buffer L ν T ρ k) (constant p μ ν T ρ k)
        q α * exp (-α * |t|))
  whole : ∀ (X : Frame I r) (T : ℝ) {q α : ℝ}, 1 ≤ q → 0 ≤ α → α < 1 →
    ∃ Z : (L → Space I) → ℝ, Measurable Z ∧ (∀ x, 0 ≤ Z x) ∧
      (∫⁻ b, ENNReal.ofReal (Z b) ∂window μ T) ≤ price p μ ν T ρ k q α ∧
      ∀ᵐ b ∂window μ T, ∀ t : ℝ,
        exp (α*|t|) * |dropAt ν p A G X t b|^q ≤ Z b

include hρ hA hp hh hc

set_option maxHeartbeats 600000 in
/-- Start with the matrix model. All parameters in the estimates use the
same choice of the address laws, before translating or choosing a threshold. -/
theorem critical (X₀ : Frame I r) :
    ∃ G k V D, Truncations p A ρ μ ν G k V D := by
  obtain ⟨d⟩ := clock_of_model hp hc X₀
  haveI : Nonempty L := nonempty_of_isProbabilityMeasure p
  choose σ hσ using fun n : ℕ ↦ addresses d.walk (n:ℝ)
  have hl : ρ < 1 := by linarith
  have H := verified hρ hA μ ν hp hh (d := d) hσ
  obtain ⟨D,_,hD⟩ := (correct hp hc X₀).1
  refine ⟨layersAt ν σ A,reserve d,limitCost d,D,H,reserve_nn d,hD,
    exact_charge H hρ hl hA hp,recursion H hρ hl hA hp hc,decreases H hρ hl hA hp,?_,
    modulus hρ hA μ ν hp hh (d := d) hσ,?_,?_,?_⟩
  · exact fun X _ hm T t ↦ estimate hρ hA μ ν hp hh (d := d) hσ X hm T t
  · exact fun X T _ ht _ hq ↦ centered hρ hA μ ν hp hh (d := d) hσ X T ht (hD X) hq
  · exact fun X T t _ _ hq hu ↦ decay hρ hA μ ν hp hh (d := d) hσ X T t hq hu
  · exact fun X T _ _ hq ha hu ↦ maximal hρ hA μ ν hp hh (d := d) hσ X T hq ha hu

end Conclusions

section Norms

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
variable {G : Frame I r → (L → Space I) → ℕ → Space (Fin r) → ℝ≥0∞}
    {k V D : ℝ} {T : ℝ} (H : Truncations p A ρ μ ν G k V D)

include H in
omit [BorelSpace (Space I)] [ν.IsAddHaarMeasure] in
set_option maxHeartbeats 580000 in
theorem norms (T : ℝ) {q α : ℝ} (hq : 1 ≤ q) (hu : α < 1) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (X : Frame I r) (t : ℝ),
      (0 ≤ t → eLpNorm (residual ν p A G X t) (ENNReal.ofReal q) (window μ T) ≤ C) ∧
      eLpNorm (dropAt ν p A G X t) (ENNReal.ofReal q) (window μ T) ≤
        C * ENNReal.ofReal (exp (-(α/q) * |t|)) := by
  let U := ENNReal.ofReal ((q/(1/2))^q) *
    laplaceBudget (window μ T) (allowance L ν T ρ k D) (tailCost μ ν T ρ V) (1/2)
  let M := momentFactor (buffer L ν T ρ k) (constant p μ ν T ρ k) q α
  let F := ENNReal.ofReal M
  haveI : IsFiniteMeasure (window μ T) := by
    constructor
    rw [window,Measure.restrict_apply_univ]
    exact measure_closedBall_lt_top
  have hp : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hr : 0 ≤ 1/q := by positivity
  have hf : U ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (laplace_finite (by norm_num) _ _)
  have hF : F ≠ ∞ := ENNReal.ofReal_ne_top
  refine ⟨(U+F)^(1/q),ENNReal.rpow_ne_top_of_nonneg hr
    (ENNReal.add_ne_top.mpr ⟨hf,hF⟩),fun X t ↦ ⟨?_,?_⟩⟩
  · intro ht
    rw [lp_from_moment hp]
    apply ENNReal.rpow_le_rpow _ hr
    exact (from_laplace hp (by norm_num : (0 : ℝ) < 1/2)
      (H.exponential X T ht (by norm_num))).trans le_self_add
  rw [lp_from_moment hp]
  have hs := H.powers X T t hq hu
  rw [ENNReal.ofReal_mul' (exp_pos _).le] at hs
  refine (ENNReal.rpow_le_rpow hs hr).trans ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hr,ENNReal.ofReal_rpow_of_nonneg (exp_pos _).le hr,
    ← exp_mul,show -α * |t| * (1/q) = -(α/q) * |t| by ring]
  exact mul_le_mul_left (ENNReal.rpow_le_rpow le_add_self hr) _

end Norms

end Interaction
end
