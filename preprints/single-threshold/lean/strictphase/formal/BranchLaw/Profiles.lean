import BranchLaw.Words

/-! # The same measurable functions as in the recovery theorem -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace BranchLaw
open FlagRecovery.Barrier Heights Slices Recovery
open scoped BoundedContinuousFunction

section System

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
    (R : ∀ m : ℕ, Law (levels p A r) Prod.snd d.M d.D (m:ℝ) (σ m))

def field (G : Frame I r → (L → Space I) → ℕ → Space (Fin r) → ℝ≥0∞) (b : L → Space I)
    (X : Frame I r) := Recovery.profile (G X b)

structure Profiles (p : Measure L) (A : L → InvertibleMatrix I) (ρ : ℝ)
    (μ : Measure (L → Space I)) (ν : Measure (Space (Fin r)))
    (G : Frame I r → (L → Space I) → ℕ → Space (Fin r) → ℝ≥0∞) : Prop where
  joint : ∀ X n, Measurable (fun z : (L → Space I) × Space (Fin r) ↦ G X z.1 n z.2)
  energy : ∃ c : ℝ, 0 < c ∧ ∀ X (t : ℝ) (n : ℕ),
    (∫⁻ b, ∫⁻ x, G X b n x ^ 2 ∂ν ∂window μ t) ≤
      cost μ ν t ρ * ENNReal.ofReal c * ENNReal.ofReal (exp n)
  outside : ∀ X b x, x ∉ range (position A b X) → totalDensity (G X b) x = 0
  layers : ∀ X, ∀ᵐ b ∂μ,
    Layers ν ((iid p).map (position A b X)) (closedBall 0 (radius ρ b)) (G X b)
  split : ∀ X, ∀ᵐ b ∂μ, Split ν p A X b (field G b)
  words : ∀ X, ∀ᵐ b ∂μ, ∀ᵐ x ∂ν, ∀ n : ℕ,
    field G b X x = ∑ w : Word L n, term p A b (field G b) X w x

include hρ hA hp hh R in
set_option maxHeartbeats 850000 in
theorem verified : Profiles p A ρ μ ν (layersAt ν σ A) := by
  have hl : ρ < 1 := by linarith
  have hok := applicable hρ hA μ ν hp hh R
  have hs (X : Frame I r) : ∀ᵐ b ∂μ, Split ν p A X b (field (layersAt ν σ A) b) := by
    filter_upwards [hok X,ae_all_iff.mpr (fun i ↦ hok (update A X i))] with b hx hj
    exact splitting hρ hA ν hp hh R X b hx hj
  refine ⟨fun X n ↦ (moments hρ hA μ ν hp hh R X 0 n).1,
    ⟨limitCost d,by unfold limitCost; positivity,
      fun X t n ↦ (moments hρ hA μ ν hp hh R X t n).2⟩,?_,
    fun X ↦ (hok X).mono fun _ h ↦ h.layers,hs,
    all_lengths (F := totalAt ν σ A) hs⟩
  intro X b x hx
  haveI := (funded hp R X).1.finite
  exact le_antisymm (iSup_le fun n ↦ (vanishes ν (σ n (X,0)) (position_meas hρ hl hA b X)
    (range_compact hρ hl hA b X) hx).le) bot_le

include hρ hA hp hh hc in
theorem build (X : Frame I r) : ∃ G, Profiles p A ρ μ ν G := by
  obtain ⟨q⟩ := clock_of_model hp hc X
  haveI : Nonempty L := nonempty_of_isProbabilityMeasure p
  choose B hB using fun n : ℕ ↦ addresses q.walk (n:ℝ)
  exact ⟨_,verified hρ hA μ ν hp hh (d := q) hB⟩

end System

section RealProfile

open RowWalk Address Matrix
variable {I : Type*} [Fintype I] [LinearOrder I] {r : ℕ}
    {L : Type*} [Fintype L] {A : L → InvertibleMatrix I} {ρ : ℝ}
    (hρ : 0 ≤ ρ)
    (hA : ∀ i x, ‖(A i).val.toEuclideanLin x‖ ≤ ρ * ‖x‖)
    {ω τ : ℕ → L} {n : ℕ} {w : Word L n}
open Metric
variable [MeasurableSpace (Space I)] [BorelSpace (Space I)]
    [MeasurableSpace (Space (Fin r))] [BorelSpace (Space (Fin r))]
    {μ : Measure (L → Space I)}
    {ν : Measure (Space (Fin r))} [ν.IsAddHaarMeasure]
variable [MeasurableSpace L] [MeasurableSingletonClass L]
variable {p : Measure L} [IsProbabilityMeasure p]
    (hp : ∀ i, 0 < p.real {i}) (hh : ρ < 1/2) (hc : CriticalModel p A r)
variable {G : Frame I r → (L → Space I) → ℕ → Space (Fin r) → ℝ≥0∞}
    (H : Profiles p A ρ μ ν G)

omit [LinearOrder I] [Fintype L] [MeasurableSpace (Space I)] [BorelSpace (Space I)]
    [MeasurableSpace (Space (Fin r))] [BorelSpace (Space (Fin r))]
    [MeasurableSpace L] [MeasurableSingletonClass L] in
lemma field_nn (G : Frame I r → (L → Space I) → ℕ → Space (Fin r) → ℝ≥0∞)
    (b : L → Space I) (X : Frame I r) (x : Space (Fin r)) :
    0 ≤ field G b X x := ENNReal.toReal_nonneg

include H

omit [BorelSpace (Space I)] [ν.IsAddHaarMeasure] [IsProbabilityMeasure p]
    [MeasurableSingletonClass L] in
lemma Profiles.meas (X : Frame I r) :
    Measurable (fun z : (L → Space I) × Space (Fin r) ↦ field G z.1 X z.2) :=
  (Measurable.iSup (H.joint X)).ennreal_toReal

omit [BorelSpace (Space I)] [ν.IsAddHaarMeasure] [IsProbabilityMeasure p]
    [MeasurableSingletonClass L] in
lemma Profiles.meas_at (X : Frame I r) (b : L → Space I) :
    Measurable (field G b X) :=
  (H.meas X).comp (measurable_const.prodMk measurable_id)

omit [BorelSpace (Space I)] [ν.IsAddHaarMeasure] [IsProbabilityMeasure p]
    [MeasurableSingletonClass L] in
lemma Profiles.support (X : Frame I r) (b : L → Space I) :
    {x | 0 < field G b X x} ⊆ range (position A b X) := by
  intro x hx
  by_contra hn
  exact (not_lt.mpr (show field G b X x = 0 by
    unfold field Recovery.profile
    rw [H.outside X b x hn,ENNReal.toReal_zero]).le) hx

omit [BorelSpace (Space I)] [IsProbabilityMeasure p] [MeasurableSingletonClass L] in
theorem Profiles.positive (X : Frame I r) :
    ∀ᵐ b ∂μ, 0 < ν {x | 0 < field G b X x} ∧
      Returns ν ((iid p).map (position A b X)) (field G b X) := by
  filter_upwards [H.layers X] with b hb
  have h := recovery hb
  refine ⟨?_,h⟩
  by_contra! hzero
  have ht : ∀ᵐ x ∂ν, field G b X x ≤ 0 := by
    exact ae_iff.mpr (by simpa only [not_le] using le_bot_iff.mp hzero)
  have he : (∫⁻ x, ENNReal.ofReal (field G b X x) ∂ν) = 0 := by
    calc
      _ = ∫⁻ _ : Space (Fin r), (0:ℝ≥0∞) ∂ν :=
        lintegral_congr_ae (ht.mono fun _ h₀ ↦ ENNReal.ofReal_eq_zero.mpr h₀)
      _ = 0 := by simp
  exact ENNReal.zero_ne_top (he.symm.trans h.unbounded_mass)

end RealProfile

end BranchLaw
end
