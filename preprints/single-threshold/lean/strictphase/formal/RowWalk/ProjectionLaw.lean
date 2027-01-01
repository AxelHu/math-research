import RowWalk.Transpose

/-! # Critical singularity in the original column convention -/

noncomputable section
open Filter Real Set
open scoped Classical BigOperators ENNReal NNReal Topology
namespace RowWalk
open Matrix

section ProjectionLaw

open MeasureTheory FlagRecovery.Barrier
variable {I : Type*} [Fintype I] [LinearOrder I] {r : ℕ}
    {L : Type*} {n : ℕ} {A : L → InvertibleMatrix I}
    [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L]
    {p : Measure L} [IsProbabilityMeasure p]
open Address Irreducible Projection

/-- H(p) plus the top exterior growth rate is zero.  All logs are natural. -/
def Critical (p : Measure L) (A : L → InvertibleMatrix I) (r : ℕ) :=
  Tendsto (fun m : ℕ ↦ (m:ℝ)⁻¹ *
    mean p (fun w : Word L m ↦ log (op (forward r (matrices A w)))))
    atTop (𝓝 (cost p))

omit [MeasurableSingletonClass L] [IsProbabilityMeasure p] in
lemma Critical.rows (h : Critical p A r) :
    Tendsto (opRate p (rowAction r A)) atTop (𝓝 (cost p)) := by
  refine h.congr' ?_
  filter_upwards with m
  exact congrArg (fun f : Word L m → ℝ ↦ (m:ℝ)⁻¹ * mean p f)
    (funext (fun w ↦ (log_forward r A w).symm))

theorem Test.projected_loss (test : Test p (rowAction r A) n) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ m : ℕ, ∀ X : Frame I r, ∀ z : ℝ,
    tailProb p (fun w : Word L m ↦ log (op (forward r (matrices A w))) -
      log (X.jacobian (matrices A w))) z ≤ C * Real.exp (-c*z) := by
  obtain ⟨C,c,hC,hc,ht⟩ := test.prob_loss
  refine ⟨C,c,hC,hc,fun m X z ↦ ?_⟩
  have he : (fun w : Word L m ↦ log (op (forward r (matrices A w))) -
      log (X.jacobian (matrices A w))) = loss (rowAction r A) X.blade := by
    funext w
    rw [loss,log_forward,read_norm]
  rw [he]
  exact ht m X.blade X.unit z

variable [MeasurableSpace (Space I)] [BorelSpace (Space I)]
    [MeasurableSpace (Space (Fin r))] [BorelSpace (Space (Fin r))]

set_option maxHeartbeats 700000 in
theorem Test.singular (test : Test p (rowAction r A) n)
    {ν : Measure (Space (Fin r))} [ν.IsAddHaarMeasure]
    (hp : ∀ i, 0 < p.real {i}) (hr : 0 < r) (hu : r < Fintype.card I)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hl : ρ < 1)
    (small : ∀ i x, ‖(A i).val.toEuclideanLin x‖ ≤ ρ * ‖x‖)
    (hs : Strong (fun i ↦ forward r (A i)))
    (hc : Critical p A r)
    (b : L → Space I) (X : Frame I r) :
    ((iid p).map (coded (affine (fun i ↦ (A i).val.toEuclideanLin) b))).map X.read ⟂ₘ ν := by
  let T := rowAction r A
  let g := increment p T Frame.blade
  let R := fun (Y : Frame I r) (i : L) ↦ (Y.stretch (A i)).toEuclideanLin
  have h : Motion T Frame.blade (update A) := actual r A
  obtain ⟨α,q,K,_,ha,_,_,_,hcoup⟩ := test.synchronize h
  have det (Y : Frame I r) (i : L) : 0 < (R Y i).det := by
    unfold R
    rw [realize_det]
    exact Y.det_positive _
  have eq (Y : Frame I r) (i : L) : g Y i = log |(R Y i).det| - log (p.real {i}) := by
    rw [abs_of_pos (det Y i)]
    change log ‖pull r (A i) Y.blade‖ - _ = log ((Y.stretch (A i)).toEuclideanLin.det) - _
    rw [realize_det,← Y.stretch_eq,Y.jacobian_eq]
  exact singular_irreducible p hp _ b hρ hl small (update A) Frame.read Frame.nonexpanding
    R (fun Y i ↦ (det Y i).ne') (fun Y i ↦ Y.read_step (A i))
    g eq (envelope_nn p T) h.bounded hcoup (speed_nn T) (h.variation ha)
    (test.drift h hc.rows X) (paid p T) Frame.blade Frame.unit (h.paid_act hp)
    (proper_dim hr hu) (paid_strong hp (row_strong A hs))
    (paid_limit hp (test.rank_limit X.unit)) X

end ProjectionLaw

end RowWalk
end
