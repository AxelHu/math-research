import Interaction.Branches

/-! # The window average and uniform control of weights -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace Interaction
open FlagRecovery.Barrier Heights Slices Recovery
open scoped BoundedContinuousFunction
open Metric

section Window

open RowWalk Address Matrix BranchLaw
variable {I : Type*} [Fintype I] [LinearOrder I] {r : ℕ} {L : Type*} [Fintype L]
    {A : L → InvertibleMatrix I} {ρ : ℝ}

def extent (L : Type*) [Fintype L] (T ρ : ℝ) := (Fintype.card L : ℝ) * T / (1-ρ)

omit [LinearOrder I] in
lemma covers (hl : ρ < 1) {b : L → Space I} {T : ℝ}
    (hb : b ∈ closedBall 0 T) : radius ρ b ≤ extent L T ρ := by
  unfold radius extent
  apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr hl.le)
  calc
    _ ≤ ∑ _i : L, T :=
      Finset.sum_le_sum fun i _ ↦ (norm_le_pi_norm b i).trans (mem_closedBall_zero_iff.mp hb)
    _ = _ := by simp

variable [MeasurableSpace (Space (Fin r))] [BorelSpace (Space (Fin r))]
    (ν : Measure (Space (Fin r))) [ν.IsAddHaarMeasure]

omit [BorelSpace (Space (Fin r))] in
lemma error_mono (X : Frame I r) (R : ℝ) (m : ℕ) {s u : ℝ} (hs : s ≤ u) :
    error ν A X R m s ≤ error ν A X R m u := by
  refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _
  exact mul_le_mul_of_nonneg_left
    (measureReal_mono (closedBall_subset_closedBall hs) measure_closedBall_lt_top.ne)
      (exp_pos _).le

variable {T : Type*} [MeasurableSpace T] {π₀ : Measure T}
    {b : L → L → T → ℝ≥0∞} {Z : T → ℝ≥0∞}

lemma integrate (h : ∀ i j, Measurable (b i j)) (C E : ℝ≥0∞) (B : L → L → ℝ≥0∞)
    (hh : ∀ i j, i ≠ j → (∫⁻ t, b i j t ∂π₀) ≤ B i j)
    (hz : ∀ᵐ t ∂π₀, Z t ≤ C * crossSum L (fun i j ↦ b i j t) + E) :
    (∫⁻ t, Z t ∂π₀) ≤ C * crossSum L B + E * π₀ univ := by
  apply (lintegral_mono_ae hz).trans
  rw [lintegral_add_left ((measurable_const (a := C)).mul (cross_meas h)),lintegral_const_mul _ (cross_meas h),lintegral_const]
  exact add_le_add (mul_le_mul_right (cross_average h B hh) _) le_rfl

end Window

section Averaged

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
set_option maxHeartbeats 650000 in
theorem averaged (X : Frame I r) {R : ℝ} (hr : 0 < R) (m : ℕ) (T : ℝ) :
    (∫⁻ b, defect ν p A (layersAt ν σ A) X R b ∂window μ T) ≤
      ENNReal.ofReal (2*R)⁻¹ *
        crossSum L (fun i j ↦ cost μ ν T ρ * paid p A σ X m i univ * paid p A σ X m j univ) +
      error ν A X R m (extent L T ρ) * μ (closedBall 0 T) := by
  have hl : ρ < 1 := by linarith
  have hf := fun m ↦ (hσ m).finite
  have H := verified hρ hA μ ν hp hh hσ
  have hv := applicable hρ hA μ ν hp hh hσ
  have ha : ∀ᵐ b ∂μ, ∀ i, Valid p A ρ ν σ (update A X i) b :=
    ae_all_iff.mpr fun i ↦ hv (update A X i)
  rw [← Measure.restrict_apply_univ (μ := μ) (closedBall 0 T)]
  refine integrate (meet_meas (p := p) ν hρ hl hA hf X m) _ _ _
    (fun _ _ h ↦ meet_average μ ν hρ hl hA hf hh X m h T) ?_
  unfold window
  filter_upwards [ae_restrict_of_ae (H.split X),ae_restrict_of_ae ha,
    ae_restrict_mem measurableSet_closedBall] with b hs hvb hb
  refine (assemble μ ν hρ hl hA hp hf H X hr m b hs hvb).trans ?_
  exact add_le_add le_rfl (error_mono ν X R m (covers hl hb))

end Averaged

section ClockCost

open RowWalk Address Matrix BranchLaw
variable {I : Type*} [Fintype I] [LinearOrder I] {r : ℕ} {L : Type*} [Fintype L]
    {A : L → InvertibleMatrix I} [MeasurableSpace L] [MeasurableSingletonClass L]
    {p : Measure L} [IsProbabilityMeasure p]
    {d : Clock (levels p A r) Prod.snd} {σ : ℕ → Frame I r × ℝ → Measure (ℕ → L)}
    (hσ : ∀ m : ℕ, Law (levels p A r) Prod.snd d.M d.D (m:ℝ) (σ m))

def reserve (d : Clock (levels p A r) Prod.snd) := 2*d.D + d.J

lemma reserve_nn (d : Clock (levels p A r) Prod.snd) : 0 ≤ reserve d := by
  unfold reserve
  linarith only [d.walk.D0,d.walk.J0]

lemma movement (d : Clock (levels p A r) Prod.snd) (X : Frame I r) (i : L) :
    |rise p A X i| ≤ reserve d := by
  let s : Frame I r × ℝ := (X,0)
  let u := (levels p A r).move s i
  have he : u.2 = 0 + rise p A X i := rfl
  have hu := d.walk.correct u
  have hs := d.walk.correct s
  change |d.M u - u.2| ≤ d.D at hu
  change |d.M s - 0| ≤ d.D at hs
  have hw : |d.M u - d.M s| ≤ d.J := d.walk.jump s i
  rw [abs_le,he,zero_add] at hu
  rw [abs_le] at hw hs
  unfold reserve
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma step_bound (d : Clock (levels p A r) Prod.snd) (hp : ∀ i, 0 < p.real {i})
    (X : Frame I r) (i : L) :
    X.jacobian (A i) ≤ p.real {i} * exp (reserve d) := by
  have he := exp_le_exp.mpr (abs_le.mp (movement d X i)).2
  rw [rise,exp_sub,exp_log (X.jacobian_pos _),exp_log (hp i),div_le_iff₀ (hp i)] at he
  exact he.trans_eq (mul_comm _ _)

include hσ

lemma mass_at (X : Frame I r) {m : ℕ} (hm : 0 < m) :
    |(σ m (X,0)).real univ - m| ≤ reserve d := by
  rw [(hσ m).mass]
  have ht : lift Prod.snd (m:ℝ) (X,0) = m := zero_add _
  have ha := Heights.near d.walk (ht.symm ▸ (Nat.cast_pos.mpr hm))
  rwa [ht] at ha

lemma paid_mass (X : Frame I r) {m : ℕ} (hm : 0 < m) (i : L) :
    paid p A σ X m i univ ≤ ENNReal.ofReal (p.real {i}) * ENNReal.ofReal (m + reserve d) := by
  haveI := (hσ m).finite
  rw [paid,Measure.smul_apply,smul_eq_mul]
  apply mul_le_mul_right
  have hb := (abs_le.mp (mass_at hσ (update A X i) hm)).2
  rw [← ENNReal.ofReal_toReal (measure_ne_top (σ m (update A X i,0)) univ)]
  apply ENNReal.ofReal_le_ofReal
  rw [Measure.real] at hb
  linarith

end ClockCost

end Interaction
end
