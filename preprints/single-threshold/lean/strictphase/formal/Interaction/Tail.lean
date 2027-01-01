import Interaction.Bounds

/-! # An exponential tail and a uniform moment of the centred cap -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace Interaction
open FlagRecovery.Barrier Heights Slices Recovery
open scoped BoundedContinuousFunction
open Metric

section Levels

variable {Ω : Type*} [MeasurableSpace Ω] {π₀ : Measure Ω}
    {f : Ω → ℝ} {u c a q : ℝ}

def band (f : Ω → ℝ) (c q : ℝ) (n : ℕ) :=
  {x | c + n < f x}.indicator
    (fun _ ↦ ENNReal.ofReal (exp (q * (c + n + 1))))

omit [MeasurableSpace Ω] in
lemma bands_dominate (hq : 0 ≤ q) (f : Ω → ℝ) (c : ℝ) (x : Ω) :
    ENNReal.ofReal (exp (q * f x)) ≤
      ENNReal.ofReal (exp (q*c)) + ∑' n, band f c q n x := by
  rcases le_or_gt (f x) c with h|h
  · exact (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (mul_le_mul_of_nonneg_left h hq))).trans
      le_self_add
  let n := ⌈f x - c⌉₊ - 1
  have hn : n + 1 = ⌈f x - c⌉₊ := Nat.sub_add_cancel (Nat.ceil_pos.mpr (sub_pos.mpr h))
  have h₁ : (n:ℝ) < f x - c := Nat.lt_ceil.mp (by omega)
  have h₂ := Nat.le_ceil (f x - c)
  rw [← hn,Nat.cast_add,Nat.cast_one] at h₂
  refine le_trans ?_ (le_add_left (ENNReal.le_tsum (f := fun k ↦ band f c q k x) n))
  rw [band,indicator_of_mem (show x ∈ {x | c + n < f x} from by
      change c + (n:ℝ) < f x
      linarith)]
  exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) hq))

lemma band_cost (hf : Measurable f) (n : ℕ) (hc : 0 ≤ a)
    (he : π₀ {x | c + n < f x} ≤ ENNReal.ofReal (a * exp (-(n:ℝ)))) (q : ℝ) :
    (∫⁻ x, band f c q n x ∂π₀) ≤
      ENNReal.ofReal (a * exp (q*(c+1))) * ENNReal.ofReal (exp (q-1)) ^ n := by
  rw [band,lintegral_indicator (measurableSet_lt measurable_const hf),setLIntegral_const]
  refine (mul_le_mul_right he _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (exp_pos _).le,← ENNReal.ofReal_pow (exp_pos _).le,
    ← ENNReal.ofReal_mul (mul_nonneg hc (exp_pos _).le),← exp_nat_mul]
  congr 1
  rw [mul_left_comm,← exp_add,mul_assoc,← exp_add]
  ring_nf

end Levels

section Laplace

variable {Ω : Type*} [MeasurableSpace Ω] {π₀ : Measure Ω}
    {f : Ω → ℝ} {u c a q : ℝ}

def laplaceBudget (π₀ : Measure Ω) (c a q : ℝ) :=
  ENNReal.ofReal (exp (q*c)) * π₀ univ +
    ENNReal.ofReal (a * exp (q*(c+1))) * (1 - ENNReal.ofReal (exp (q-1)))⁻¹

lemma laplace_finite [IsFiniteMeasure π₀] (hu : q < 1) (c a : ℝ) :
    laplaceBudget π₀ c a q ≠ ∞ := by
  have hh : ENNReal.ofReal (exp (q-1)) < 1 :=
    ENNReal.ofReal_lt_one.mpr (exp_lt_one_iff.mpr (by linarith))
  exact ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _),
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hh).ne')⟩

theorem laplace (hf : Measurable f) (ha : 0 ≤ a)
    (he : ∀ n : ℕ, π₀ {x | c + n < f x} ≤ ENNReal.ofReal (a * exp (-(n:ℝ))))
    (hq : 0 ≤ q) :
    (∫⁻ x, ENNReal.ofReal (exp (q * f x)) ∂π₀) ≤ laplaceBudget π₀ c a q := by
  have hm (n : ℕ) : Measurable (band f c q n) :=
    measurable_const.indicator (measurableSet_lt measurable_const hf)
  refine (lintegral_mono (bands_dominate hq f c)).trans ?_
  rw [lintegral_add_left (measurable_const (a := ENNReal.ofReal (exp (q*c)))),
    lintegral_const,lintegral_tsum (fun i ↦ (hm i).aemeasurable),laplaceBudget]
  apply add_le_add le_rfl
  refine (ENNReal.tsum_le_tsum (fun n ↦ band_cost hf n ha (he n) q)).trans_eq ?_
  rw [ENNReal.tsum_mul_left,ENNReal.tsum_geometric]

end Laplace

section LeftTail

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

def tailCost (μ : Measure (L → Space I)) (ν : Measure (Space (Fin r)))
    (T ρ k : ℝ) := (cost μ ν T ρ).toReal * k * exp 1 / 4

include hρ hA hp hh hσ

set_option maxHeartbeats 670000 in
theorem left_tail (X : Frame I r) (T t a : ℝ) :
    window μ T {b | curve ν (layersAt ν σ A) X t b < t - a - reserve d - 1} ≤
      ENNReal.ofReal (tailCost μ ν T ρ (limitCost d) * exp (-a)) := by
  have H := verified hρ hA μ ν hp hh hσ
  have hl : ρ < 1 := by linarith
  have hk : 0 ≤ limitCost d := by unfold limitCost; positivity
  obtain h | h := le_or_gt (t-a) 0
  · have he : {b | curve ν (layersAt ν σ A) X t b < t-a-reserve d-1} = ∅ := by
      apply eq_empty_of_forall_notMem
      intro b
      change ¬curve ν (layersAt ν σ A) X t b < t-a-reserve d-1
      have hz : 0 ≤ curve ν (layersAt ν σ A) X t b := ENNReal.toReal_nonneg
      linarith only [h,reserve_nn d,hz]
    rw [he,measure_empty]
    exact bot_le
  let m : ℕ := ⌈t-a⌉₊
  have hm : 0 < m := Nat.ceil_pos.mpr h
  let Z := fun b ↦ ENNReal.ofReal (4*exp t)⁻¹ *
    ∫⁻ x, layersAt ν σ A X b m x ^ 2 ∂ν
  have he : Measurable (curve ν (layersAt ν σ A) X t) :=
    (clip_meas H X _).ennreal_toReal
  apply (rare (u := Z) (measurableSet_lt he measurable_const) ?_).trans
  · unfold Z
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul_right (moments hρ hA μ ν hp hh hσ X T m).2 _).trans ?_
    rw [← ENNReal.ofReal_toReal (cost_finite μ ν T hh),
      ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ← ENNReal.ofReal_mul' (exp_pos _).le,← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = (cost μ ν T ρ).toReal * limitCost d / 4 * exp (m - t) := by
        rw [exp_sub,mul_inv]
        ring
      _ ≤ (cost μ ν T ρ).toReal * limitCost d / 4 * exp (1 + -a) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply exp_le_exp.mpr
        have hx : (m:ℝ) < t - a + 1 := Nat.ceil_lt_add_one h.le
        linarith
      _ = _ := by rw [tailCost,exp_add]; ring
  · apply ae_restrict_of_ae
    filter_upwards [unusual hρ hl hA μ ν hp hh hσ X hm t] with b hb
    intro hlow
    apply hb
    exact lt_of_lt_of_le hlow (by gcongr; exact Nat.le_ceil _)

end LeftTail

section Centered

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

def allowance (L : Type*) [Fintype L] (ν : Measure (Space (Fin r))) (T ρ k D : ℝ) :=
  2 + k + room L ν T ρ + D

include hρ hA hp hh hσ

include μ in
lemma abs_meas (X : Frame I r) (t : ℝ) :
    Measurable (fun b ↦ |residual ν p A (layersAt ν σ A) X t b|) := by
  have H := verified hρ hA μ ν hp hh hσ
  simp only [← Real.norm_eq_abs]
  exact (((clip_meas H X (exp t)).ennreal_toReal.sub_const t).sub_const
    (correction p A X)).norm

set_option maxHeartbeats 640000 in
theorem abs_tail (X : Frame I r) (T : ℝ) {t : ℝ} (ht : 0 ≤ t) {D : ℝ}
    (hd : |correction p A X| ≤ D) {a : ℝ} (ha : 0 ≤ a) :
    window μ T {b | allowance L ν T ρ (reserve d) D + a <
        |residual ν p A (layersAt ν σ A) X t b|} ≤
      ENNReal.ofReal (tailCost μ ν T ρ (limitCost d) * exp (-a)) := by
  refine le_trans ?_ (left_tail hρ hA μ ν hp hh hσ X T t a)
  apply measure_mono_ae
  unfold window
  filter_upwards [ae_restrict_of_ae (applicable hρ hA μ ν hp hh hσ X),
    ae_restrict_mem measurableSet_closedBall] with b hv hb
  intro h
  change curve ν (layersAt ν σ A) X t b < t-a-reserve d-1
  change allowance L ν T ρ (reserve d) D + a < |residual ν p A (layersAt ν σ A) X t b| at h
  unfold residual allowance at h
  have hu := ceiling hρ (by linarith) hA ν hσ X t hb hv
  rw [max_eq_left ht] at hu
  have hk : 0 ≤ room L ν T ρ := measureReal_nonneg
  rcases lt_abs.mp h with h|h <;> linarith only [h,ha,hu,(abs_le.mp hd).1,(abs_le.mp hd).2,hk]

theorem centered (X : Frame I r) (T : ℝ) {t : ℝ} (ht : 0 ≤ t) {D : ℝ}
    (hd : |correction p A X| ≤ D) {q : ℝ} (hq : 0 ≤ q) :
    (∫⁻ b, ENNReal.ofReal (exp (q * |residual ν p A (layersAt ν σ A) X t b|)) ∂window μ T) ≤
      laplaceBudget (window μ T) (allowance L ν T ρ (reserve d) D)
        (tailCost μ ν T ρ (limitCost d)) q := by
  apply laplace (abs_meas hρ hA μ ν hp hh hσ X t) _ _ hq
  · unfold tailCost limitCost
    positivity
  intro n
  exact abs_tail hρ hA μ ν hp hh hσ X T ht hd (Nat.cast_nonneg n)

end Centered

end Interaction
end
