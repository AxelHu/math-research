import CutOverlaps.PacketGainRowList

/-! A monotone information curve with a uniform endpoint estimate.
At a single test the ordinary grid can be passed to the translated
curve for at most log₂ 3 bits, independently of depth. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Cells Phase Line

variable {K : Set unitInterval} (q : Source K)

namespace Source

def track (t : ℝ) := cmi q.paths (words q.A 1) (q.gate t) (blank _)

theorem nested_gate {t u : ℝ} (le : t ≤ u) : (q.gate u).refines (q.gate t) := by
  intro w v h
  exact (q.gate_at t _ _).mpr (Phase.nested (depth_mono le) ((q.gate_at u _ _).mp h))

theorem track_mono : Monotone q.track := by
  intro t u le
  apply cmi_right
  rw [pair_unit]
  exact q.nested_gate le

theorem track_le (t : ℝ) : q.track t ≤ q.data.information := by
  have e : trivialCells q.A = blank _ := Cells.ext (fun z => (blank_at z).symm)
  change q.track t ≤ (seen q.model).pointInfo (bernoulli q.ν) 1
  rw [track,cmi,pair_unit,CutOverlaps.Observation.pointInfo,entropyOf,e]
  exact sub_le_sub_left
    ((seen q.model).alone_read (bernoulli q.ν) _ (q.translated (depth t))) _

theorem gate_size (t : ℝ) (x y : Path q.A) (h : y ∈ (q.gate t).atPoint x) :
    |q.output x - q.output y| ≤ period (depth t) :=
  Phase.close ((q.gate_at t x y).mp h).symm

theorem transfer_ordinary (t : ℝ) :
    entropy q.paths univ (q.atScale t) (q.gate t) ≤ three := by
  refine fixed_bill q.paths (location_at q.model (precision t)) ?_
  intro x y h
  exact (q.gate_size t x y h).trans
    (Components.tolerance_anti (Nat.cast_le.mpr (precision_le t)))

theorem gate_bill (R : Cells (Path q.A)) {t : ℝ} (large : 2 ≤ t)
    (close : ∀ x y, y ∈ R.atPoint x → |q.output x - q.output y| ≤ radius (depth t)) :
    entropy q.paths univ (q.gate t) R ≤ 1 / (depth t:ℝ) * three :=
  (fringe_bill q.paths (q.gate_at t) (by unfold depth; positivity) close).trans
    (mul_le_mul_of_nonneg_right (q.rare large) three_nonneg)

theorem moved_bill (R : Cells (Path q.A)) (i : ℕ) {t : ℝ} (large : 2 ≤ t)
    (close : ∀ x y, y ∈ R.atPoint x →
      |q.output (shift i x) - q.output (shift i y)| ≤ radius (depth t)) :
    entropy q.paths univ (Grid.moved (q.gate t) i) R ≤ 1 / (depth t:ℝ) * three := by
  have h := fringe_bill q.paths (Y := Grid.moved (q.gate t) i)
    (f := q.output ∘ shift i) (v := depth t) (θ := q.offset)
    (fun x y => q.gate_at t (shift i x) (shift i y)) (by unfold depth; positivity) close
  have e : q.paths.real (strip (q.output ∘ shift i) (depth t) q.offset (radius (depth t))) =
      q.paths.real (strip q.output (depth t) q.offset (radius (depth t))) :=
    (shift_preserving (bernoulli q.ν) i).measureReal_preimage
      (measurable_strip q.output_measurable _ _ _).nullMeasurableSet
  rw [e] at h
  exact h.trans (mul_le_mul_of_nonneg_right (q.rare large) three_nonneg)

end Source
end DistinctPressure.PacketGain
