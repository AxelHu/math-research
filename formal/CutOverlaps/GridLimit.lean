import CutOverlaps.GridLower

/-! The entropy of arbitrarily fine grids has a limit after
division by the level. This gives the ratio of the one-letter
projection entropy and the Lyapunov integral. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
namespace CutOverlaps.Phase.Presentation
open Components Angles Cells

variable {A 𝕜 K : Type*} [MeasurableSpace A] [RCLike 𝕜]
    {g : A → 𝕜 → 𝕜} {I J Z : Set 𝕜} {r : RegularSystem g I J}
    (s : Presentation r.inner K) [CompactSpace I] [Fintype A] [Nonempty A]
    [MeasurableSingletonClass A] [MeasurableSpace 𝕜] [BorelSpace 𝕜] [Fintype K]
    (d : Distortion.Data g Z) (live : Z.Nonempty) (sub : Z ⊆ I) (p : Process A)

include d live sub in
theorem grid_limit :
    Tendsto (fun L : ℕ => entropyOf p (s.coding.cell 0 L) / L) atTop (𝓝 (s.ratio p)) := by
  apply tendsto_order.mpr
  constructor
  · intro t lt
    obtain ⟨u,tu,us⟩ := exists_between lt
    filter_upwards [s.grid_lower d live sub p us,eventually_gt_atTop 0] with L bound pos
    exact tu.trans_le ((le_div_iff₀ (by positivity : (0:ℝ) < L)).mpr bound)
  intro t gt
  obtain ⟨u,su,ut⟩ := exists_between gt
  have prof := s.entropy_profile d live sub p u su
  have small := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_gt_atTop (entropyOf p (s.coding.cell 0 0)/(t-u)))
  filter_upwards [prof,small,eventually_gt_atTop 0] with L bound slack pos
  have cost := (div_lt_iff₀ (sub_pos.mpr ut)).mp slack
  have base := bound 0
  rw [zero_add] at base
  apply (div_lt_iff₀ (by positivity : (0:ℝ) < L)).mpr
  linarith only [cost,base]

end CutOverlaps.Phase.Presentation
