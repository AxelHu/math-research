import Interaction.Rates

/-! # The canonical Poisson correction and the signed identity -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace Interaction
open FlagRecovery.Barrier Heights Slices Recovery
open scoped BoundedContinuousFunction
open Metric

section Corrector

open RowWalk Address Projection Irreducible Matrix BranchLaw
variable {I : Type*} [Fintype I] [LinearOrder I] {r : ℕ}
    {L : Type*} [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L]
    {p : Measure L} [IsProbabilityMeasure p] {A : L → InvertibleMatrix I}

def correction (p : Measure L) [IsProbabilityMeasure p] (A : L → InvertibleMatrix I)
    (X : Frame I r) :=
  let P := directions p (update (r := r) A)
  P.poisson (P.drift (rise p A)) X

set_option maxHeartbeats 520000 in
theorem drift (hp : ∀ i, 0 < p.real {i}) (hc : CriticalModel p A r) (X : Frame I r) :
    let P := directions p (update (r := r) A)
    P.Decays (P.drift (rise p A)) := by
  dsimp only
  rcases hc with ⟨hr,hu,hs,hprox,hc⟩|⟨he,hc,_⟩
  · obtain ⟨_,⟨test⟩⟩ := Escape.exterior_test hp hr hu hs hprox
    let T := rowAction r A
    let g := RowWalk.increment p T Frame.blade
    have eq : (rise p A (r := r)) = g := by
      funext Y i
      rw [rise,Y.jacobian_eq]
      rfl
    rw [eq]
    have h : Motion T Frame.blade (update A) := actual r A
    obtain ⟨α,q,K,_,ha,_,_,_,mix⟩ := test.synchronize h
    exact mix.critical (speed_nn T) (h.variation ha) (test.drift h hc.rows X)
  · let P := directions p (update (r := r) A)
    have heq : P.drift (rise p A) = (fun _ ↦ 0) := by
      funext W
      simp only [Chain.drift,rise,square_frame he]
      exact hc
    rw [heq]
    refine ⟨fun _ ↦ 0,summable_zero,?_⟩
    intro n W
    suffices P.atTime (fun _ ↦ 0) n W = 0 by rw [this,abs_zero]
    induction n generalizing W with
    | zero => rfl
    | succ n ih => simp [Chain.atTime,Chain.step,ih]

theorem correct (hp : ∀ i, 0 < p.real {i}) (hc : CriticalModel p A r) (X : Frame I r) :
    (∃ D, 0 ≤ D ∧ ∀ W : Frame I r, |correction p A W| ≤ D) ∧
      ∀ W : Frame I r, ∑ i, p.real {i} *
        (rise p A W i + correction p A (update A W i) - correction p A W) = 0 := by
  let P := directions p (update (r := r) A)
  have hd := drift hp hc X
  exact ⟨hd.bound,P.mean_zero _ hd⟩

end Corrector

section Real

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

def curve (ν : Measure (Space (Fin r)))
    (G : Frame I r → (L → Space I) → ℕ → Space (Fin r) → ℝ≥0∞)
    (X : Frame I r) (t : ℝ) (b : L → Space I) :=
  (clip ν G X (exp t) b).toReal

def residual (ν : Measure (Space (Fin r))) (p : Measure L) [IsProbabilityMeasure p]
    (A : L → InvertibleMatrix I)
    (G : Frame I r → (L → Space I) → ℕ → Space (Fin r) → ℝ≥0∞)
    (X : Frame I r) (t : ℝ) (b : L → Space I) :=
  curve ν G X t b - t - correction p A X

def dropAt (ν : Measure (Space (Fin r))) (p : Measure L)
    (A : L → InvertibleMatrix I)
    (G : Frame I r → (L → Space I) → ℕ → Space (Fin r) → ℝ≥0∞)
    (X : Frame I r) (t : ℝ) (b : L → Space I) :=
  (defect ν p A G X (exp t) b).toReal

include H hρ hl hA
omit [IsProbabilityMeasure p] [MeasurableSingletonClass L] in
lemma shifted (hp : ∀ i, 0 < p.real {i}) (X : Frame I r) (t : ℝ) (b : L → Space I) :
    (incoming ν p A G X (exp t) b).toReal =
      ∑ i, p.real {i} * curve ν G (update A X i) (t + rise p A X i) b := by
  unfold incoming
  rw [ENNReal.toReal_sum (fun i _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (clip_finite H hρ hl hA _ _ _))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (hp i).le,curve,exp_add,rise,
    exp_sub,exp_log (X.jacobian_pos _),exp_log (hp i),← mul_div_assoc]

theorem recursion (hp : ∀ i, 0 < p.real {i}) (hc : CriticalModel p A r)
    (X : Frame I r) :
    ∀ᵐ b ∂μ, ∀ t : ℝ,
      dropAt ν p A G X t b =
        (∑ i, p.real {i} * curve ν G (update A X i) (t + rise p A X i) b) -
          curve ν G X t b ∧
      residual ν p A G X t b =
        (∑ i, p.real {i} * residual ν p A G (update A X i) (t + rise p A X i) b) -
          dropAt ν p A G X t b := by
  filter_upwards [exact_charge H hρ hl hA hp X] with b h
  intro t
  have hb := h _ (exp_pos t).le
  have he := congrArg ENNReal.toReal hb.2
  rw [ENNReal.toReal_add (clip_finite H hρ hl hA X _ b) (defect_finite H hρ hl hA X _ b),
    shifted H hρ hl hA hp] at he
  change curve ν G X t b + dropAt ν p A G X t b = _ at he
  refine ⟨by linarith only [he],?_⟩
  have hz := (correct hp hc X).2 X
  have heq (i) : p.real {i} * residual ν p A G (update A X i) (t + rise p A X i) b =
      p.real {i} * curve ν G (update A X i) (t + rise p A X i) b -
      p.real {i} * (rise p A X i + correction p A (update A X i) - correction p A X) -
      p.real {i} * (t + correction p A X) := by
    unfold residual
    ring
  simp_rw [heq,Finset.sum_sub_distrib]
  rw [hz,← Finset.sum_mul,letter_total p,residual]
  linarith only [he]

end Real

end Interaction
end
