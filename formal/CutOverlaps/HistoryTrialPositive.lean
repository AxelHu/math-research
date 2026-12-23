import CutOverlaps.HistoryTrialBinary

/-! If the invariant set is nontrivial, the packet information
inequality itself proves the positive dimension needed in the tests. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts DistinctPressure
open DistinctPressure.PacketGain Pressure Pressure.Interval
open scoped Classical
namespace CutOverlaps.History.Trial
open Cells Phase Tail
variable {σ : Type*} [Fintype σ] [Nonempty σ] {G : Generators σ} {K : Set unitInterval}
    {A B J₀ n m : ℕ} {ε ζ κ : ℝ} {D : Distortion.Data G.map Line.segment}

theorem separated_info (q : Source K) (r : Original G q)
    (apart : ∀ i j, ∀ v w, dist ((r.piece i).act v) ((r.piece j).act w) ≤
      period n → i = j) :
    Dictionary.price q.ν id ≤ q.data.information := by
  have head (x : Path q.A) : q.seed x = (r.piece (x 0)).act (q.seed (shift 1 x)) := by
    apply Subtype.ext
    exact (q.seed_row x 1).trans (r.action _ _)
  have read : (PacketGain.location q.model n).refines (symbol (id : q.A → q.A)) := by
    intro x y hit
    have close : dist (q.seed y) (q.seed x) ≤ period n := by
      rw [Subtype.dist_eq, Real.dist_eq]
      exact Phase.close ((PacketGain.location_at q.model n x y).mp hit)
    rw [head y,head x] at close
    exact apart _ _ _ _ close
  have step := single_gain q.ν q.model id (grid q.model.core n)
  rw [symbol_price] at step
  change Dictionary.price q.ν id - entropy (Line.independent q.ν) univ
    (symbol id) (PacketGain.location q.model n) ≤ q.data.information at step
  rw [Dictionary.Shared.known _ read,sub_zero] at step
  exact step

theorem positive (analytic : ∀ i, AnalyticOnNhd ℝ (G.map i) unitInterval)
    (moves : ¬ ∃ x ∈ unitInterval, ∀ i, G.map i x = x)
    (compact : IsCompact K) (live : K.Nonempty)
    (pre : G.family.system.Preimages K) (inv : Invariant G K) :
    0 < (dimH K).toReal := by
  obtain ⟨D⟩ := Jet.data G.mapsTo analytic (Markers.interval G analytic).slope
  obtain ⟨p,n,one,nonempty,apart⟩ := binary D live pre inv moves
  let q := wordSource G analytic inv p.ν (fun i => (p.piece i).length)
    (fun i => (p.piece i).value) nonempty 1 Nat.one_pos
  let r : Original G q := Original.realize G analytic inv p.ν p.piece nonempty 1 Nat.one_pos
  have le := separated_info _ r apart
  have price : 1 ≤ Dictionary.price p.ν id := by rw [p.price]; exact one
  have bound := q.below compact live
  by_contra! bad
  have zero := le_antisymm bad ENNReal.toReal_nonneg
  rw [zero,zero_mul] at bound
  exact (not_le_of_gt zero_lt_one) (price.trans (le.trans bound))

end CutOverlaps.History.Trial
