import Interaction.Bounds

/-! # Averages in both time directions and the integer comparison -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace Interaction
open FlagRecovery.Barrier Heights Slices Recovery
open scoped BoundedContinuousFunction
open Metric

section Envelope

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

lemma convex_le {f : L → ℝ} {B : ℝ} (h : ∀ i, f i ≤ B) :
    ∑ i, p.real {i} * f i ≤ B := by
  refine (Finset.sum_le_sum (s := Finset.univ)
    (fun i _ ↦ mul_le_mul_of_nonneg_left (h i) (measureReal_nonneg (μ := p) (s := {i})))).trans_eq ?_
  rw [← Finset.sum_mul,letter_total p,one_mul]

include hρ hA hp hh hσ

theorem envelope (X : Frame I r) (T : ℝ) :
    ∀ᵐ b ∂window μ T, ∀ t : ℝ,
      dropAt ν p A (layersAt ν σ A) X t b ≤
        min (max t 0 + 2 + 2*reserve d + room L ν T ρ) (exp t * (exp (reserve d) * room L ν T ρ)) := by
  have hl : ρ < 1 := by linarith
  have hv (i) := applicable hρ hA μ ν hp hh hσ (update A X i)
  have H := verified hρ hA μ ν hp hh hσ
  unfold window
  filter_upwards [ae_restrict_of_ae (ae_all_iff.mpr hv),ae_restrict_mem measurableSet_closedBall]
    with b hb hT
  intro t
  have hd := ENNReal.toReal_mono (incoming_finite H hρ hl hA X (exp t) b)
    (tsub_le_self (b := clip ν (layersAt ν σ A) X (exp t) b))
  rw [shifted H hρ hl hA hp] at hd
  refine hd.trans (convex_le (fun i ↦ le_min ?_ ?_))
  · refine (ceiling hρ hl hA ν hσ _ _ hT (hb i)).trans ?_
    have hm : max (t + rise p A X i) 0 ≤ max t 0 + reserve d :=
      max_le (add_le_add (le_max_left _ _) (abs_le.mp (movement d X i)).2)
        (add_nonneg (le_max_right _ _) (reserve_nn _))
    linarith only [hm]
  · refine (tiny_cap hρ hl hA μ ν H _ _ hT).trans ?_
    rw [exp_add,mul_assoc]
    have he : 0 ≤ room L ν T ρ := measureReal_nonneg
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (abs_le.mp (movement d X i)).2) he)
      (exp_pos _).le

end Envelope

section Uniform

open BranchLaw RowWalk Address Matrix
variable {I : Type*} [Fintype I] [LinearOrder I] {r : ℕ} {L : Type*} [Fintype L]
    {A : L → InvertibleMatrix I} {ρ : ℝ}
    [MeasurableSpace (Space I)] [MeasurableSpace (Space (Fin r))] [BorelSpace (Space (Fin r))]
    {μ : Measure (L → Space I)} {ν : Measure (Space (Fin r))} [ν.IsAddHaarMeasure]
    [MeasurableSpace L] [MeasurableSingletonClass L] {p : Measure L} [IsProbabilityMeasure p]
    {G : Frame I r → (L → Space I) → ℕ → Space (Fin r) → ℝ≥0∞}
    (H : Profiles p A ρ μ ν G)
variable (hρ : 0 ≤ ρ) (hl : ρ < 1)
    (hA : ∀ i x, ‖(A i).val.toEuclideanLin x‖ ≤ ρ * ‖x‖)

include H hρ hl hA

omit [MeasurableSingletonClass L] [IsProbabilityMeasure p] in
theorem decreases (hp : ∀ i, 0 < p.real {i}) (X : Frame I r) :
    ∀ᵐ b ∂μ, ∀ s t : ℝ, s ≤ t →
      dropAt ν p A G X t b ≤ exp (t-s) * dropAt ν p A G X s b := by
  filter_upwards [exact_charge H hρ hl hA hp X] with b hb
  intro s t h
  have hn (i x) : 0 ≤ pieces p A G X b i x :=
    mul_nonneg (div_pos (hp i) (X.jacobian_pos _)).le (field_nn _ _ _ _)
  have he := normalized_charge (ν := ν) hn (exp_pos s).le (exp_le_exp.mpr h)
  rw [← (hb _ (exp_pos _).le).1,← (hb _ (exp_pos _).le).1] at he
  have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (defect_finite H hρ hl hA _ _ _)) he
  rw [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (exp_pos _).le,
    ENNReal.toReal_ofReal (exp_pos _).le] at hh
  rw [exp_sub,div_mul_eq_mul_div,le_div_iff₀ (exp_pos _),mul_comm]
  exact hh

omit [MeasurableSingletonClass L] [IsProbabilityMeasure p] in
theorem integer_bound (hp : ∀ i, 0 < p.real {i}) (X : Frame I r) :
    ∀ᵐ b ∂μ, ∀ t : ℝ, 0 ≤ t →
      dropAt ν p A G X t b ≤ exp 1 * dropAt ν p A G X ⌊t⌋₊ b := by
  filter_upwards [decreases H hρ hl hA hp X] with b hb
  intro t ht
  apply (hb _ _ (Nat.floor_le ht)).trans
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith only [Nat.lt_floor_add_one t]))
    ENNReal.toReal_nonneg

end Uniform

section Average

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

def buffer (L : Type*) [Fintype L] (ν : Measure (Space (Fin r))) (T ρ k : ℝ) :=
  2 + 2*k + room L ν T ρ

def constant (p : Measure L) (μ : Measure (L → Space I)) (ν : Measure (Space (Fin r)))
    (T ρ k : ℝ) := 4 * mixingCost p μ ν T ρ + exp k * sizeCost μ ν T ρ

omit [MeasurableSpace (Space I)] [BorelSpace (Space I)] [MeasurableSingletonClass L]
    [MeasurableSpace L] [BorelSpace (Space (Fin r))] [LinearOrder I]
    [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure] [IsProbabilityMeasure p] in
lemma buffer_one (T ρ : ℝ) {u : ℝ} (hu : 0 ≤ u) : 1 ≤ buffer L ν T ρ u := by
  have hb : 0 ≤ room L ν T ρ := measureReal_nonneg
  unfold buffer
  linarith

omit [BorelSpace (Space I)] [BorelSpace (Space (Fin r))]
    [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure] [LinearOrder I] in
lemma constant_nn (T ρ k : ℝ) : 0 ≤ constant p μ ν T ρ k :=
  add_nonneg (mul_nonneg (by norm_num) (mixing_nonneg μ ν T ρ))
    (mul_nonneg (exp_pos _).le (size_nonneg μ ν T ρ))

include hρ hA hp hh hσ

lemma small_average (X : Frame I r) (T t : ℝ) :
    (∫⁻ b, defect ν p A (layersAt ν σ A) X (exp t) b ∂window μ T) ≤
      ENNReal.ofReal (exp t * (exp (reserve d) * sizeCost μ ν T ρ)) := by
  have H := verified hρ hA μ ν hp hh hσ
  let C := exp t * (exp (reserve d) * room L ν T ρ)
  calc
    _ ≤ ∫⁻ _y, ENNReal.ofReal C ∂window μ T := by
      apply lintegral_mono_ae
      filter_upwards [envelope hρ hA μ ν hp hh hσ X T] with b hb
      have hn : 0 ≤ room L ν T ρ := measureReal_nonneg
      exact (ENNReal.le_ofReal_iff_toReal_le
        (defect_finite H hρ (by linarith) hA X (exp t) b)
          (show 0 ≤ C by unfold C; positivity)).mpr ((hb t).trans (min_le_right _ _))
    _ = _ := by
      rw [lintegral_const,window,Measure.restrict_apply_univ,
        ← ofReal_measureReal (μ := μ) (s := closedBall 0 T) measure_closedBall_lt_top.ne,
        ← ENNReal.ofReal_mul' measureReal_nonneg]
      simp only [sizeCost,C,room,mul_assoc]

set_option maxHeartbeats 640000 in
lemma first_moment (X : Frame I r) (T t : ℝ) :
    (∫⁻ b, defect ν p A (layersAt ν σ A) X (exp t) b ∂window μ T) ≤
      ENNReal.ofReal (exp (-|t|) * (constant p μ ν T ρ (reserve d) *
        (|t| + buffer L ν T ρ (reserve d)) ^ 2)) := by
  have h₁ := mixing_nonneg (p := p) μ ν T ρ
  have h₂ := mul_nonneg (exp_pos (reserve d)).le (size_nonneg μ ν T ρ)
  have hv : 1 ≤ buffer L ν T ρ (reserve d) := buffer_one ν T ρ (reserve_nn d)
  have he := le_mul_of_one_le_right h₂ (one_le_pow₀
    (show 1 ≤ |t| + buffer L ν T ρ (reserve d) by linarith [abs_nonneg t]) (n := 2))
  rw [constant,add_mul]
  rcases le_total 0 t with ht|ht
  · rw [show -|t| = -t by rw [abs_of_nonneg ht]]
    refine (nonnegative_time hρ hA μ ν hp hh hσ X T ht).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (add_le_add ?_ he) (exp_pos _).le))
    rw [mul_comm 4,mul_assoc,show (4:ℝ) = 2^2 by norm_num,← mul_pow]
    have hD := reserve_nn d
    apply mul_le_mul_of_nonneg_left _ h₁
    apply pow_le_pow_left₀ (by positivity) _ 2
    rw [abs_of_nonneg ht]
    unfold buffer
    have hn : 0 ≤ room L ν T ρ := measureReal_nonneg
    linarith
  · refine (small_average hρ hA μ ν hp hh hσ X T t).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [show -|t|=t by rw [abs_of_nonpos ht,neg_neg]]
    exact mul_le_mul_of_nonneg_left
      (he.trans (le_add_of_nonneg_left (by positivity))) (exp_pos _).le

end Average

end Interaction
end
