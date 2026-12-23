import CutOverlaps.HistoryOrientPayments
import CutOverlaps.HistoryOrientChoice

/-! A separated pair of child squares is distinguished by
at least one of the two possible output observations. -/

noncomputable section
open Set Metric MeasureTheory Filter Topology
open scoped Classical
namespace CutOverlaps.History.Oriented
open Cells Phase Components GroupGain Step.Plane
open DistinctPressure.PacketGain.Clock (Inspect light light_pair light_mass
  light_meas pay_heavy multiplier multiplier_nn split_period)
variable {X Y S : Type}
  [MeasurableSpace X] [MeasurableSingletonClass X] [Fintype X]
  [MeasurableSpace Y] [MeasurableSingletonClass Y] [Fintype Y]
  [MeasurableSpace S] [MeasurableSingletonClass S] [Fintype S]
  {N L m k F A u e J : ℕ} {a h η β δ ε c : ℝ}

open Sets.Scan (plane plane_dist plane_close)
open GateGrowth (bin_digit)
variable (μ : Measure X) [IsProbabilityMeasure μ] (Q : Measure Y) [IsProbabilityMeasure Q]
    (y : Y → ℂ)

variable (proj : PlaneGain.Code) (x : X → GridPoint) (d : Bool → Y → ℂ)

variable (M : Choice a h η F)

theorem observe (geom : Frame y d a h) (pa : 0 < a) (ph : 0 < h) (pe : 0 < η)
    (fit : Ready M A e) (le : u ≤ N) (depth : M.K ≤ N-u)
    (signal : η ≤ contrast μ x (2^(N-u)))
    (kept : ∀ b, PlaneGain.Fits proj x N (d b))
    {s t : X × Y} (ht : t ∈ (row X y (u+A)).atPoint s)
    (ps : 0 < (μ.prod Q).real ((row X y (u+A+(F+e))).atPoint s))
    (pt : 0 < (μ.prod Q).real ((row X y (u+A+(F+e))).atPoint t))
    {i : Fin 2} (far : period (u+A+F) < |pointVector X y s i-pointVector X y t i|) :
    ∃ b g, (noise proj x (d b) N).Known g ∧ (∀ z, g z ∈ Icc 0 1) ∧
      M.gain ≤ Step.mean (μ.prod Q) ((row X y (u+A+(F+e))).atPoint t) g -
        Step.mean (μ.prod Q) ((row X y (u+A+(F+e))).atPoint s) g := by
  have lo : period (u+A+F) < dist (y t.2) (y s.2) := by
    rw [dist_comm]
    exact far.trans_le (plane_dist _ _ i)
  obtain ⟨b,f,unit,gap⟩ := geom.select μ x M pa ph pe fit le depth signal lo (near y ht)
  let g := fun z : X × Y => f (x z.1 + planeBin N (d b z.2))
  have known : (noise proj x (d b) N).Known g := by
    intro v w hw
    refine congrArg f ((kept b).2 (Set.mem_range_self w) (Set.mem_range_self v) ?_)
    rw [map_add,map_add]
    exact hw
  refine ⟨b,g,known,fun _ => unit _,?_⟩
  have it : Integrable g (μ.prod Q) := Integrable.of_finite
  rw [cell,measureReal_prod_prod,probReal_univ,one_mul] at ps pt
  rw [cell,cell,Step.mean_product it,Step.mean_product it]
  refine Step.mean_gap it.integral_prod_right (Set.to_countable _).measurableSet
    (Set.to_countable _).measurableSet ps pt ?_
  intro a₀ ha b₀ hb
  exact (min_le_left _ _).trans (gap (d b a₀) (d b b₀)
    (geom.close M ph fit b (near y ha)) (geom.close M ph fit b (near y hb)))

end CutOverlaps.History.Oriented
