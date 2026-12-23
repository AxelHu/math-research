import CutOverlaps.HistoryMarkerChart
import CutOverlaps.HistoryMarkerWalk

/-! The finite orbit of the polynomial frame is precisely the
orbit of genuine word charts, with the innermost letter first. -/

noncomputable section
open Set Filter Topology DistinctPressure
open scoped Classical
namespace CutOverlaps.History.Markers
open Line
local notation "seg" => Line.segment

variable {A : Type*} {f : A → ℝ → ℝ}

def columns (d : ℕ) (h : MarkerChart seg) (j : Fin (d+1)) :=
  AnalyticField.column h j.val

def plane (d : ℕ) (h : MarkerChart seg) :=
  Submodule.span ℝ (range (columns d h))

theorem frame (d : ℕ) (h : MarkerChart seg) :
    ChartFrame (AnalyticField.fields seg) h (columns d h) := fun _ _ => rfl

variable (c : A → MarkerChart seg) (hm : ∀ i, MapsTo (c i).C seg seg)

def action (i : A) : AnalyticField seg →ₗ[ℝ] AnalyticField seg :=
  AnalyticField.pullback (c i).C (c i).analytic (hm i) (fun _ h => (c i).regular h)

theorem pull : PullsBack (AnalyticField.fields seg) (action c hm) (fun i => (c i).C) :=
  AnalyticField.pullsBack (fun i => (c i).C) (fun i => (c i).analytic) hm
    (fun i _ h => (c i).regular h)

theorem apply_letter (d : ℕ) (h : MarkerChart seg) (i : A) :
    plane d (h.comp (c i) (hm i)) = (plane d h).map (action c hm i) := by
  refine chartFrame_step (Icc_infinite zero_lt_one) (uniqueDiffOn_Icc zero_lt_one)
    (pull c hm) i (hm i) (fun _ hx => (c i).regular hx)
    (frame d h) (frame d (h.comp (c i) (hm i))) (a := 1) (b := 0) ?_
  intro x _
  rw [one_mul,add_zero]
  rfl

theorem dilation (d : ℕ) (h : MarkerChart seg) {i : A} {a : ℝ} (nz : a ≠ 0)
    (eq : ∀ x ∈ seg, h.C ((c i).C x) = a * h.C x) :
    (plane d h).map (action c hm i) = plane d h := by
  symm
  refine chartFrame_step (Icc_infinite zero_lt_one) (uniqueDiffOn_Icc zero_lt_one)
    (pull c hm) i (hm i) (fun _ hx => (c i).regular hx)
    (frame d h) (frame d h) (a := a⁻¹) (b := 0) ?_
  intro x hx
  rw [eq x hx,inv_mul_cancel_left₀ nz,add_zero]

theorem word_plane (d : ℕ) (h : MarkerChart seg) (n : ℕ) (w : Fin (n+1) → A) :
    plane d (wordChart h c hm n w) = visit (action c hm) (plane d h) (List.ofFn w) := by
  induction n with
  | zero =>
    rw [wordChart,apply_letter c hm,List.ofFn_succ,List.ofFn_zero,visit,visit]
  | succ n ih =>
    rw [wordChart,apply_letter c hm,List.ofFn_succ,visit,ih]

end CutOverlaps.History.Markers
