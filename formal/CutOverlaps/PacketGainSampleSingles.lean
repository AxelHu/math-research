import CutOverlaps.PacketGainSampleRows

/-! Exponential separation of the actual support implies all
one-segment experiments. The precision and markers can depend
on the outer loss fraction but precede all row tolerances. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Cells Components TestGeometry Pressure Pressure.Interval
open CutOverlaps.History.Cylinder
open scoped Pointwise

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k c a : ℕ} {B : Type}

open Filter
namespace Stage


variable {f g : σ}
    {p : ℕ → LipEnd unitInterval → ℝ}
    (analytic : ∀ i, AnalyticOnNhd ℝ (G.map i) unitInterval)
    (h : Invariant G K) (valid : ∀ n, G.family.system.Target n (p n))



theorem singles {E : ℕ}
    (geom : Geometry G K f g)
    (moves : ¬ ∃ x ∈ unitInterval, ∀ i, G.map i x = x)
    (np : ¬ CutOverlaps.History.Markers.Projective G.map) (sep : Separated G E) :
    Singles G analytic h valid := by
  intro θ pos small
  have part : 0 < θ/4 := by positivity
  have le : ∀ n : ℕ, portion (θ/4) n ≤ n := portion_le (by linarith only [small])
  have trials := separated_selection G analytic moves np f (portion_growth part)
    (Eventually.of_forall le) sep pos
  obtain ⟨s,ready,live⟩ := (trials.and (eventually_gt_atTop 0)).exists
  letI : NeZero s := ⟨live.ne'⟩
  obtain ⟨l,marks,_,ok⟩ := ready.exists
  obtain ⟨F,tests⟩ := ok 2
  let B : Fin s → Piece G := fun i => ⟨l+1,marks i⟩
  let u : ℕ → ℕ := fun i => i+1
  have grow : Tendsto u atTop atTop := tendsto_atTop.2 fun m => by
    filter_upwards [eventually_ge_atTop m] with i big
    exact big.trans (Nat.le_succ i)
  have hn : ∀ i, 0 < u i := fun _ => Nat.succ_pos _
  refine ⟨0,?_⟩
  intro τ tol
  refine ⟨u,hn,fun i => simple G f g B (portion (θ/4) (u i)),grow,
    grow.eventually (outer_bound B pos f g),?_⟩
  exact single_rows analytic h valid B geom pos small tol tests u hn grow

end Stage
end DistinctPressure.PacketGain
