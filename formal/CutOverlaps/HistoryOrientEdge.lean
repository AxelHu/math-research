import CutOverlaps.HistoryScanAddress
import CutOverlaps.StepPlanePayment
import CutOverlaps.StepSquareDetection
import CutOverlaps.GateGrowthBatch
import CutOverlaps.PlaneGainBatch

/-! A pair of possible orientations protects against a
one-dimensional law in the plane. The two displacement
edges may have different origins. -/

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

variable (μ : Measure X) [IsProbabilityMeasure μ] (x : X → GridPoint)

theorem choose {d : ℕ} {b s : ℝ} (M : Settings a h η 1) (pa : 0 < a) (ph : 0 < h) (pe : 0 < η)
    (hd : 0 < d) (pb : 0 < b) (scale : b / period L = d)
    (fine : 4 ≤ η/4*d ∧ 4 ≤ M.γ/4*d)
    (lower : M.β*b ≤ 2^1*s) (upper : s ≤ M.β*b)
    {z₀ z₁ w₀ w₁ : ℂ} (area : a*s^2 ≤ |Step.detPlane (z₁-z₀) (w₁-w₀)|)
    (h₁ : ‖z₁-z₀‖ ≤ h*s) (h₂ : ‖w₁-w₀‖ ≤ h*s)
    (read : η ≤ contrast μ x d) :
    Distinguishes μ x L M.γ s z₀ z₁ ∨ Distinguishes μ x L M.γ s w₀ w₁ := by
  have ps := pos_of_mul_pos_right ((mul_pos M.start pb).trans_le lower) (by positivity)
  obtain ⟨f,p,z,hz,seen⟩ := physical hd pb scale read
  let G := fun w => response μ x f (planeBin L w)
  have close (w : ℂ) (hw : ‖z-w‖ ≤ 2*h*s) : |G z-G w| ≤ η/2 :=
    (p.response_probe μ x).distance hd scale fine.1 _ _
      ((mul_le_mul_of_nonneg_left hw (by norm_num)).trans (M.anchor ph pb upper))
  rcases edge (G := G) pa ph ps pb M.pos pe area h₁ h₂
      (M.moves pa ph ps lower) M.cost hz seen close with yes|yes
  · exact Or.inl (apply_edge M hd pb scale fine.2 upper p yes)
  exact Or.inr (apply_edge M hd pb scale fine.2 upper p yes)


end CutOverlaps.History.Oriented
