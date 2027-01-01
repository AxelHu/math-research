import Interaction.Modulation
import Interaction.Tail

/-! # Deterministic control of increments of both curves -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace Interaction
open FlagRecovery.Barrier Heights Slices Recovery
open scoped BoundedContinuousFunction
open Metric

section Monotone

open BranchLaw
variable {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {e : X ≃ᵐ X} {p J R : ℝ} {f g : X → ℝ} {G : ℕ → X → ℝ≥0∞}

lemma rises (ν : Measure X) (f : X → ℝ) {S : ℝ} (h : R ≤ S) :
    cap ν R f ≤ cap ν S f :=
  lintegral_mono fun _ ↦ ENNReal.ofReal_le_ofReal (min_le_min_left _ h)

lemma falls (ν : Measure X) (hf : ∀ x, 0 ≤ f x) {S : ℝ} (hr : 0 ≤ R) (h : R ≤ S) :
    ENNReal.ofReal R * cap ν S f ≤ ENNReal.ofReal S * cap ν R f := by
  unfold cap
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro x
  dsimp only
  rw [← ENNReal.ofReal_mul hr,← ENNReal.ofReal_mul (hr.trans h),
    mul_min_of_nonneg _ _ hr,mul_min_of_nonneg _ _ (hr.trans h),mul_comm R S]
  exact ENNReal.ofReal_le_ofReal
    (min_le_min (mul_le_mul_of_nonneg_right h (hf _)) le_rfl)

lemma exp_shift {s t x y : ℝ} (h : s ≤ t) (hi : x ≤ y)
    (hs : exp s * y ≤ exp t * x) (hn : 0 ≤ x) (hd : t-s ≤ 1) :
    0 ≤ y-x ∧ y-x ≤ exp 1 * (t-s) * x := by
  have hu : y ≤ exp (t-s) * x := by
    rw [exp_sub,div_mul_eq_mul_div,le_div_iff₀ (exp_pos _),mul_comm]
    exact hs
  have he : exp (t-s) - 1 ≤ exp 1 * (t-s) := by
    have ht := mul_le_mul_of_nonneg_left (add_one_le_exp (-(t-s))) (exp_pos (t-s)).le
    rw [← exp_add,add_neg_cancel,exp_zero] at ht
    nlinarith only [ht,mul_le_mul_of_nonneg_right (exp_le_exp.mpr hd) (sub_nonneg.mpr h)]
  exact ⟨sub_nonneg.mpr hi,by nlinarith only [hu,mul_le_mul_of_nonneg_right he hn]⟩

end Monotone

section Growth

open BranchLaw RowWalk Address Matrix
variable {I : Type*} [Fintype I] [LinearOrder I] {r : ℕ} {L : Type*} [Fintype L]
    {A : L → InvertibleMatrix I} {ρ : ℝ}
    [MeasurableSpace (Space I)] [MeasurableSpace (Space (Fin r))] [BorelSpace (Space (Fin r))]
    {μ : Measure (L → Space I)} {ν : Measure (Space (Fin r))} [ν.IsAddHaarMeasure]
    [MeasurableSpace L] {p : Measure L}
    {G : Frame I r → (L → Space I) → ℕ → Space (Fin r) → ℝ≥0∞}
    (H : Profiles p A ρ μ ν G)
variable (hρ : 0 ≤ ρ) (hl : ρ < 1)
    (hA : ∀ i x, ‖(A i).val.toEuclideanLin x‖ ≤ ρ * ‖x‖)

include H hρ hl hA
lemma curve_diff (X : Frame I r) (b : L → Space I) {s t : ℝ} (h : s ≤ t) (hd : t-s ≤ 1) :
    0 ≤ curve ν G X t b - curve ν G X s b ∧
      curve ν G X t b - curve ν G X s b ≤ exp 1 * (t-s) * curve ν G X s b := by
  have hfin := clip_finite H hρ hl hA X (exp t) b
  have hf := clip_finite H hρ hl hA X (exp s) b
  have hh := exp_le_exp.mpr h
  have hw := falls ν (field_nn G b X) (exp_pos s).le hh
  have hw' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf) hw
  rw [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (exp_pos _).le,
    ENNReal.toReal_ofReal (exp_pos _).le] at hw'
  exact exp_shift h (ENNReal.toReal_mono hfin (rises ν _ hh)) hw' ENNReal.toReal_nonneg hd

lemma drop_diff (hp : ∀ i, 0 < p.real {i}) (X : Frame I r) :
    ∀ᵐ b ∂μ, ∀ s t : ℝ, s ≤ t → t-s ≤ 1 →
      - (exp 1 * (t-s) * curve ν G X s b) ≤ dropAt ν p A G X t b - dropAt ν p A G X s b ∧
      dropAt ν p A G X t b - dropAt ν p A G X s b ≤ exp 1 * (t-s) * dropAt ν p A G X s b := by
  filter_upwards [exact_charge H hρ hl hA hp X,decreases H hρ hl hA hp X] with b hb hx
  have he (t) : curve ν G X t b + dropAt ν p A G X t b =
      (incoming ν p A G X (exp t) b).toReal := by
    have heq := congrArg ENNReal.toReal (hb _ (exp_pos t).le).2
    rw [ENNReal.toReal_add (clip_finite H hρ hl hA _ _ _)
      (defect_finite H hρ hl hA _ _ _)] at heq
    exact heq
  intro s t h hd
  have hu : (incoming ν p A G X (exp s) b).toReal ≤
      (incoming ν p A G X (exp t) b).toReal := by
    apply ENNReal.toReal_mono (incoming_finite H hρ hl hA _ _ _)
    rw [place_sum H hp,place_sum H hp]
    exact Finset.sum_le_sum fun i _ ↦ rises _ _ (exp_le_exp.mpr h)
  refine ⟨by linarith only [he s,he t,hu,(curve_diff H hρ hl hA X b h hd).2],?_⟩
  have hn : 0 ≤ dropAt ν p A G X s b := ENNReal.toReal_nonneg
  have ha := add_one_le_exp (-(t-s))
  have hs := mul_le_mul_of_nonneg_left ha (exp_pos (t-s)).le
  rw [← exp_add,add_neg_cancel,exp_zero] at hs
  have hv : exp (t-s) - 1 ≤ exp 1 * (t-s) := by
    nlinarith only [hs,mul_le_mul_of_nonneg_right (exp_le_exp.mpr hd) (sub_nonneg.mpr h)]
  nlinarith only [hx s t h,mul_le_mul_of_nonneg_right hv hn]

end Growth

section Modulus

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
set_option maxHeartbeats 660000 in
theorem modulus (X : Frame I r) (T : ℝ) :
    let B := buffer L ν T ρ (reserve d)
    let U := fun t ↦ residual ν p A (layersAt ν σ A) X t
    let F := fun t ↦ dropAt ν p A (layersAt ν σ A) X t
    ∀ᵐ b ∂window μ T, ∀ s : ℝ,
      |U s b| ≤ |s| + B + |correction p A X| ∧
      ∀ t : ℝ, s ≤ t → t-s ≤ 1 →
        |U t b - U s b| ≤ (exp 1 * (|s|+B) + 1) * (t-s) ∧
        |F t b - F s b| ≤ exp 1 * (|s|+B) * (t-s) := by
  have H := verified hρ hA μ ν hp hh hσ
  have hl : ρ < 1 := by linarith
  have hf := drop_diff H hρ hl hA hp X
  dsimp only
  have he := envelope hρ hA μ ν hp hh hσ X T
  unfold window at he ⊢
  filter_upwards [he,ae_restrict_of_ae hf,ae_restrict_of_ae (applicable hρ hA μ ν hp hh hσ X),
      ae_restrict_mem measurableSet_closedBall] with b hb hd hv hw
  intro s
  let B := buffer L ν T ρ (reserve d)
  let C := fun t ↦ curve ν (layersAt ν σ A) X t b
  let F := fun t ↦ dropAt ν p A (layersAt ν σ A) X t b
  have cn : 0 ≤ C s := ENNReal.toReal_nonneg
  have bn : 1 ≤ B := buffer_one ν T ρ (reserve_nn d)
  have ch : C s ≤ max s 0 + B := by
    unfold C B buffer
    linarith only [ceiling hρ hl hA ν hσ X s hw hv,reserve_nn d]
  have fh : F s ≤ |s|+B := by
    unfold F B buffer
    linarith only [(hb s).trans (min_le_left _ _),max_le (le_abs_self s) (abs_nonneg s)]
  have chi := ch.trans (add_le_add (max_le (le_abs_self s) (abs_nonneg s)) le_rfl)
  constructor
  · change |C s - s - correction p A X| ≤ _
    exact (abs_sub _ _).trans (add_le_add (abs_le.mpr
      ⟨by linarith only [cn,bn,le_abs_self s],
       by linarith only [ch,show max s 0 ≤ s + |s| from max_le (by linarith [abs_nonneg s]) (by linarith [neg_le_abs s])]⟩) le_rfl)
  intro t h hu
  have hv' : 0 ≤ exp 1 * (t-s) := mul_nonneg (exp_pos _).le (sub_nonneg.mpr h)
  have cc := mul_le_mul_of_nonneg_left chi hv'
  have ff := mul_le_mul_of_nonneg_left fh hv'
  have hh' : 0 ≤ C t - C s ∧ C t - C s ≤ exp 1 * (t-s) * C s :=
    curve_diff H hρ hl hA _ _ h hu
  have ha : -(exp 1 * (t-s) * C s) ≤ F t-F s ∧ F t-F s ≤ exp 1 * (t-s) * F s :=
    hd s t h hu
  change |C t - t - correction p A X - (C s - s - correction p A X)| ≤
    (exp 1 * (|s|+B) + 1) * (t-s) ∧ |F t - F s| ≤ exp 1 * (|s|+B) * (t-s)
  exact ⟨abs_le.mpr ⟨by nlinarith only [h,hh'.1,cc,mul_nonneg hv' cn],
    by nlinarith only [h,hh'.2,cc]⟩,
    abs_le.mpr ⟨by nlinarith only [ha.1,cc],by nlinarith only [ha.2,ff]⟩⟩

end Modulus

end Interaction
end
