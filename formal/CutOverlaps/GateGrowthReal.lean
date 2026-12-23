import CutOverlaps.GateGrowthScale
import CutOverlaps.HistoryMarkerReal

noncomputable section
open Set MeasureTheory Filter
open scoped Classical
namespace CutOverlaps.GateGrowth
open Cells Phase GroupGain DistinctPressure.PacketGain.Clock

open DistinctPressure DistinctPressure.PacketGain Pressure Pressure.Interval History
open MobiusOverlaps.Cuts
variable {σ : Type*} [Fintype σ] [Nonempty σ] {G : Generators σ}
    {J c : ℕ} {η δ ε : ℝ}

open TestGeometry Angles Components
variable {K : Set unitInterval} {m : ℕ} {p : Line.SwapPair G.map}

open Line Line.Swap

theorem from_nonprojective (sys : Line.Interval G.map)
    (moves : ¬ ∃ x ∈ Line.segment, ∀ i, G.map i x = x)
    (np : ¬ Markers.Projective G.map) : Nonempty (Line.SwapPair G.map) := by
  let i := Classical.arbitrary σ
  obtain ⟨x,hx,fixed⟩ := exists_mem_Icc_isFixedPt_of_mapsTo
    (sys.analytic i).continuousOn zero_le_one (sys.forward i)
  obtain ⟨q⟩ := sys.linearizer i hx fixed.eq
  obtain ⟨D⟩ := sys.word_data
  by_cases all : ∀ j, ∀ t ∈ Line.segment, twist q.h (G.map j) t = twist q.h (G.map j) x
  · exfalso
    refine np ⟨q.h,q.analytic,q.regular,?_⟩
    intro j
    obtain ⟨a,h⟩ := uniform_slope (coordinate q) (Line.Swap.letter sys j) (sys.forward j) hx (all j)
    have nz : a ≠ 0 := by
      intro eq
      have e := h x hx
      rw [eq,zero_mul] at e
      exact mul_ne_zero (q.regular _ (sys.forward j hx)) (abs_pos.mp (sys.slope j x hx).1) e
    refine ⟨a,q.h (G.map j 0) - a*q.h 0,0,1,by simpa using nz,?_⟩
    intro t ht
    rw [zero_mul,zero_add,div_one]
    refine ⟨one_ne_zero,?_⟩
    linarith only [q.differences (sys.forward j) (sys.analytic j) h t ht]
  obtain ⟨j,diff⟩ := not_forall.mp all
  exact construct sys D hx fixed.eq q j diff moves

/-- The two scale gates may be chosen using only the original interval
system, with the number of groups fixed before the shift length. -/
theorem gate (analytic : ∀ i, AnalyticOnNhd ℝ (G.map i) unitInterval)
    (moves : ¬ ∃ x ∈ unitInterval, ∀ i, G.map i x = x)
    (np : ¬ Markers.Projective G.map)
    (live : K.Nonempty) (pre : G.family.system.Preimages K) : Gate.Available G := by
  have sys := Markers.interval G analytic
  obtain ⟨p⟩ := from_nonprojective sys moves np
  obtain ⟨D⟩ := sys.word_data
  obtain ⟨c,h⟩ := ready p D live pre
  exact available h

end CutOverlaps.GateGrowth
