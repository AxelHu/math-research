import CutOverlaps.HistoryProfile

/-! Conditional entropy increments are concave in the law. A pointwise
upper bound for the sum of deficits therefore survives finite mixtures. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts DistinctPressure
open DistinctPressure.PacketGain Pressure Pressure.Interval
open scoped Classical
namespace CutOverlaps.History.Profile
open Cells Phase Tail

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m M J k l c e u v N : ℕ} {a b d δ ε t : ℝ}
    {D : Distortion.Data G.map Line.segment}

variable {X Y Z : Type} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure Y} [IsProbabilityMeasure ν]
    {τ : Measure Z} [IsProbabilityMeasure τ]

theorem reveal {Ω : Type} [MeasurableSpace Ω] (ρ : Measure Ω) [IsFiniteMeasure ρ]
    {U V : Cells Ω} (ref : U.refines V) (P : Cells Ω) :
    entropy ρ univ U P - entropy ρ univ V P ≤ H ρ U - H ρ V := by
  have e := slice_chain ρ MeasurableSet.univ V U P
  rw [Cells.pair_comm,absorbed ref] at e
  rw [e,difference ref]
  simpa using entropy_mono ρ MeasurableSet.univ U (P.snd V)

theorem mix_gain (f : X × Y → unitInterval) (v J : ℕ) :
    (∫ i, (level (observed ν (fun z => f (i,z))) (v+J) -
       level (observed ν (fun z => f (i,z))) v) ∂μ) ≤
    level (observed (μ.prod ν) f) (v+J) - level (observed (μ.prod ν) f) v := by
  have e := reveal (μ.prod ν) (finer f v J) (Dictionary.label Prod.fst)
  rw [GroupGain.conditional_cost,GroupGain.conditional_cost] at e
  simp_rw [on_code]
  rw [integral_sub Integrable.of_finite Integrable.of_finite]
  exact e

theorem mix_gap (f : X × Y → unitInterval) (v J : ℕ) (δ : ℝ) :
    gap (observed (μ.prod ν) f) J δ v ≤
      ∫ i, gap (observed ν (fun z => f (i,z))) J δ v ∂μ := by
  refine max_le (integral_nonneg (fun i => zero_le_gap _ _ _ _)) ?_
  refine (sub_le_sub_left (mix_gain (μ := μ) (ν := ν) f v J) _).trans ?_
  have h := integral_mono (μ := μ) Integrable.of_finite Integrable.of_finite
    (fun i => le_max_right 0 (δ*J - (level (observed ν (fun z => f (i,z))) (v+J) -
      level (observed ν (fun z => f (i,z))) v)))
  rw [integral_sub Integrable.of_finite Integrable.of_finite,integral_const,
    probReal_univ,one_smul] at h
  exact h

theorem mix_sum (f : X × Y → unitInterval) (S : Finset ℕ)
    (ok : ∀ i, ∑ v ∈ S, gap (observed ν (fun z => f (i,z))) J δ v ≤ b) :
    ∑ v ∈ S, gap (observed (μ.prod ν) f) J δ v ≤ b := by
  refine (Finset.sum_le_sum (fun v _ => mix_gap (μ := μ) (ν := ν) f v J δ)).trans ?_
  rw [←integral_finset_sum _ (fun _ _ => Integrable.of_finite)]
  simpa using integral_mono (μ := μ) Integrable.of_finite (integrable_const b) ok

end CutOverlaps.History.Profile
