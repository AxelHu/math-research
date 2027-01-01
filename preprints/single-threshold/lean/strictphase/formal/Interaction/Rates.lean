import Interaction.Average

/-! # Two costs with the mismatch probability retained -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace Interaction
open FlagRecovery.Barrier Heights Slices Recovery
open scoped BoundedContinuousFunction
open Metric

section Separation

variable {L : Type*} [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L]
    (p : Measure L) [IsProbabilityMeasure p]

def mismatch (p : Measure L) := 1 - ∑ i : L, p.real {i} ^ 2

lemma letter_total : ∑ i : L, p.real {i} = 1 := by
  rw [sum_measureReal_singleton,Finset.coe_univ,probReal_univ]

lemma mismatch_off : mismatch p = off Finset.univ (fun i ↦ p.real {i}) := by
  unfold mismatch off
  rw [sub_eq_iff_eq_add,← Finset.sum_add_distrib]
  have hg (i : L) :
      (∑ j, different (fun i ↦ p.real {i}) i j) + p.real {i} ^ 2 = p.real {i} := by
    calc
      _ = (∑ j, different (fun i ↦ p.real {i}) i j) +
        ∑ j, if i = j then p.real {i} * p.real {j} else 0 := by
          rw [Finset.sum_ite_eq,if_pos (Finset.mem_univ _),sq]
      _ = ∑ j, p.real {i} * p.real {j} := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases h : i = j <;> simp [different,h]
      _ = _ := by rw [← Finset.mul_sum,letter_total,mul_one]
  simp_rw [hg]
  exact (letter_total p).symm

lemma mismatch_nn : 0 ≤ mismatch p := by
  rw [mismatch_off]
  exact off_nn _ (fun _ ↦ measureReal_nonneg)

omit [MeasurableSingletonClass L] [IsProbabilityMeasure p] in
lemma mismatch_le : mismatch p ≤ 1 :=
  sub_le_self _ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

lemma cross_paid (C M : ℝ≥0∞) (a : L → ℝ≥0∞)
    (ha : ∀ i, a i ≤ ENNReal.ofReal (p.real {i}) * M) :
    crossSum L (fun i j ↦ C * a i * a j) ≤
      C * M ^ 2 * ENNReal.ofReal (mismatch p) := by
  let f := fun i ↦ p.real {i}
  have nn (i j : L) : 0 ≤ different f i j := by
    unfold different f
    split
    · exact le_rfl
    exact mul_nonneg measureReal_nonneg measureReal_nonneg
  rw [mismatch_off,off,ENNReal.ofReal_sum_of_nonneg
    (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ nn i j),Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ nn i j),Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  by_cases h : i = j
  · simp [h,different]
  simp only [different,if_neg h,f,ENNReal.ofReal_mul measureReal_nonneg]
  apply (mul_le_mul' (mul_le_mul_right (ha i) C) (ha j)).trans_eq
  rw [sq]
  ac_rfl

end Separation

section Jacobian

open RowWalk Address Matrix BranchLaw
variable {I : Type*} [Fintype I] [LinearOrder I] {r : ℕ} {L : Type*} [Fintype L]
    {A : L → InvertibleMatrix I} [MeasurableSpace L] [MeasurableSingletonClass L]
    {p : Measure L} [IsProbabilityMeasure p]
    {d : Clock (levels p A r) Prod.snd} {σ : ℕ → Frame I r × ℝ → Measure (ℕ → L)}
    (hσ : ∀ m : ℕ, Law (levels p A r) Prod.snd d.M d.D (m:ℝ) (σ m))

variable [MeasurableSpace (Space (Fin r))] (ν : Measure (Space (Fin r)))

lemma error_budget (d : Clock (levels p A r) Prod.snd) (hp : ∀ i, 0 < p.real {i})
    (X : Frame I r) {R : ℝ} (hr : 0 ≤ R) (m : ℕ) (s : ℝ) :
    error ν A X R m s ≤ ENNReal.ofReal
      (R * exp (reserve d) * (exp (-(m:ℝ)) * ν.real (closedBall 0 s))) := by
  let C := exp (-(m:ℝ)) * ν.real (closedBall 0 s)
  have hc : 0 ≤ C := mul_nonneg (exp_pos _).le measureReal_nonneg
  have he : ∑ i, R * (p.real {i} * exp (reserve d)) * C =
      R * exp (reserve d) * C := by
    rw [← Finset.sum_mul,← Finset.mul_sum,← Finset.sum_mul,letter_total,one_mul]
  change _ ≤ ENNReal.ofReal (_ * C)
  rw [← he,ENNReal.ofReal_sum_of_nonneg
    (fun i _ ↦ mul_nonneg (mul_nonneg hr (mul_nonneg (hp i).le (exp_pos _).le)) hc)]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← ENNReal.ofReal_mul (mul_nonneg hr (X.jacobian_pos (A i)).le)]
  exact ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (step_bound d hp X i) hr) hc)

end Jacobian

section Estimate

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

def mixingCost (p : Measure L) (μ : Measure (L → Space I)) (ν : Measure (Space (Fin r)))
    (T ρ : ℝ) := (cost μ ν T ρ).toReal * mismatch p / 2

def sizeCost (μ : Measure (L → Space I)) (ν : Measure (Space (Fin r)))
    (T ρ : ℝ) := ν.real (closedBall 0 (extent L T ρ)) * μ.real (closedBall 0 T)

omit [MeasurableSpace L] [IsProbabilityMeasure p] [MeasurableSingletonClass L] [BorelSpace (Space I)]
    [BorelSpace (Space (Fin r))] [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure]
    [LinearOrder I] in
lemma size_nonneg (T ρ : ℝ) : 0 ≤ sizeCost μ ν T ρ :=
  mul_nonneg measureReal_nonneg measureReal_nonneg

omit [BorelSpace (Space I)] [BorelSpace (Space (Fin r))]
    [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure] [LinearOrder I] in
lemma mixing_nonneg (T ρ : ℝ) : 0 ≤ mixingCost p μ ν T ρ :=
  div_nonneg (mul_nonneg ENNReal.toReal_nonneg (mismatch_nn p)) (by norm_num)

include hρ hA hp hh hσ
set_option maxHeartbeats 630000 in
theorem estimate (X : Frame I r) {m : ℕ} (hm : 0 < m) (T t : ℝ) :
    (∫⁻ b, defect ν p A (layersAt ν σ A) X (exp t) b ∂window μ T) ≤
      ENNReal.ofReal (exp (-t) * (mixingCost p μ ν T ρ * (m + reserve d) ^ 2) +
        exp (t - m) * (exp (reserve d) * sizeCost μ ν T ρ)) := by
  refine (averaged hρ hA μ ν hp hh hσ X (exp_pos t) m T).trans ?_
  have hα := mixing_nonneg (p := p) μ ν T ρ
  have hβ := size_nonneg μ ν T ρ
  have hv := reserve_nn d
  rw [ENNReal.ofReal_add (by positivity) (by positivity)]
  apply add_le_add
  · refine (mul_le_mul_right (cross_paid p _ _ _ (paid_mass hσ X hm)) _).trans_eq ?_
    have eq : exp (-t) * (mixingCost p μ ν T ρ * (m + reserve d) ^ 2) =
        (2*exp t)⁻¹ * ((cost μ ν T ρ).toReal * (m + reserve d) ^ 2 * mismatch p) := by
      rw [exp_neg,mixingCost,mul_inv]
      ring
    rw [eq,ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul' (mismatch_nn p),ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (cost_finite μ ν T hh),ENNReal.ofReal_pow (by positivity)]
  · refine (mul_le_mul_left (error_budget ν d hp X (exp_pos t).le m _) _).trans_eq ?_
    rw [← ofReal_measureReal (μ := μ) (s := closedBall 0 T) measure_closedBall_lt_top.ne,
      ← ENNReal.ofReal_mul' measureReal_nonneg,exp_sub,sizeCost,exp_neg]
    congr 1
    ring

end Estimate

section Cutoff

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

include hρ hA hp hh hσ in
theorem nonnegative_time (X : Frame I r) (T : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (∫⁻ b, defect ν p A (layersAt ν σ A) X (exp t) b ∂window μ T) ≤
      ENNReal.ofReal (exp (-t) *
        (mixingCost p μ ν T ρ * (2*t + 2 + reserve d)^2 + exp (reserve d) * sizeCost μ ν T ρ)) := by
  let m : ℕ := ⌈2*t⌉₊ + 1
  have hm : 0 < m := Nat.succ_pos _
  have h₁ : 2*t ≤ m := by
    unfold m
    push_cast
    linarith only [Nat.le_ceil (2*t)]
  have h₂ : (m:ℝ) ≤ 2*t + 2 := by
    unfold m
    push_cast
    linarith only [Nat.ceil_lt_add_one (by positivity : 0 ≤ 2*t)]
  refine (estimate hρ hA μ ν hp hh hσ X hm T t).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [mul_add (exp (-t))]
  have hD := reserve_nn d
  exact add_le_add
    (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (add_le_add_left h₂ _) 2)
        (mixing_nonneg μ ν T ρ)) (exp_pos _).le)
    (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith))
      (mul_nonneg (exp_pos _).le (size_nonneg μ ν T ρ)))

end Cutoff

end Interaction
end
