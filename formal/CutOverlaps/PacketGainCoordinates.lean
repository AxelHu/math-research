import CutOverlaps.PacketGainGrid
import CutOverlaps.PacketGainAnchor
import CutOverlaps.PacketGainRescale

/-! Use the actual ambient coordinate for the dyadic entropy profile.
Changing the coordinate grid leaves the coded point, Lyapunov
exponent and projection information unchanged. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Cells Line Components

variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    [Nonempty A] {f : A → ℝ → ℝ}
    (r : Realized f Line.segment Unit) (p : Process A)

open Phase

open Filter Topology

def actualCoding : Coding A Unit where
  value x _ := (r.observation.point x : ℝ)
  measurable _ := measurable_subtype_coe.comp r.observation.on_core
  bound := 1
  bounded x _ := by rw [abs_of_nonneg (r.coded x).1]; exact (r.coded x).2
  future x y h := funext fun _ => congrArg Subtype.val
    (r.observation.reads_future r.observation.on_core x y h)

def actual : Presentation r.system.inner Unit where
  coding := actualCoding r
  point := r.observation.point
  step := r.observation.step
  upper _ _ _ := by rw [Subtype.dist_eq,Real.dist_eq]; exact le_rfl
  lower x y t pos near := by
    rw [Subtype.dist_eq,Real.dist_eq]
    exact (near ()).trans (by linarith only [pos])

theorem actual_grid (v : ℕ) : (actual r).coding.cell 0 v = location r v := by
  apply Cells.ext
  intro x
  ext y
  rw [Coding.cell_iff,location_at,point_eq r]
  exact ⟨fun h => h (),fun h _ => h⟩

theorem scaled_entropy (sys : Interval f) (v : ℕ) :
    Tendsto (fun n : ℕ => entropyOf p (location r (v*n)) / n) atTop
      (𝓝 (v * r.observation.ratio p)) := by
  have live : Line.segment.Nonempty := ⟨0,origin⟩
  obtain ⟨d⟩ := distortion r sys
  simp only [← actual_grid]
  exact rescale ((actual r).grid_limit d live r.contains p) v

theorem scaled_info (j : ℕ) :
    Tendsto (fun n : ℕ => (seen r).pointInfo p (j*n) / n) atTop
      (𝓝 (j * r.observation.projectionEntropy p)) :=
  rescale (r.observation.info_limit r.observation.on_core
    (Presentation.injective_inner r.system) p) j

end DistinctPressure.PacketGain
