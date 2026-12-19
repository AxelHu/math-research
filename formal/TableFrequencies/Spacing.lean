import TableFrequencies.Ordered

/-! A modular separation check. Only the 17^3 possible coordinatewise
differences are inspected, with all charge differences handled at once. -/

namespace TableFrequencies.Grid

def Far (d : ℤ) : Prop := 2516 ≤ d % 20000000 ∧ d % 20000000 ≤ 19997484

instance (d : ℤ) : Decidable (Far d) := by
  unfold Far
  infer_instance

def separated (v : Point) : Bool :=
  (decide (v.x = 0) || decide (Far (row v).x)) &&
  (decide (v.x = 0 ∧ v.y = 0) || decide (Far (row v).y)) &&
  (decide (v.x = 0 ∧ v.y = 0 ∧ v.z = 0) || decide (Far (row v).z))

def differences : List ℤ := [-8,-7,-6,-5,-4,-3,-2,-1,0,1,2,3,4,5,6,7,8]

theorem mem_differences {x : ℤ} : x ∈ differences ↔ -8 ≤ x ∧ x ≤ 8 := by
  simp [differences]
  omega

set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem checked_spacing :
    (differences.all fun x => differences.all fun y => differences.all fun z =>
      separated ⟨x,y,z⟩) = true := by
  decide +kernel

theorem far_gap {d : ℤ} (h : Far d) (k : ℤ) :
    d-20000000*k ≤ -2516 ∨ 2516 ≤ d-20000000*k := by
  unfold Far at h
  omega

def diff (v w : Point) : Point := ⟨v.x-w.x,v.y-w.y,v.z-w.z⟩

theorem spacing {v w : Point} (hv : Small v) (hw : Small w) :
    ((v.x = w.x ∨ Far (row (diff v w)).x) ∧
    ((v.x = w.x ∧ v.y = w.y) ∨ Far (row (diff v w)).y)) ∧
    ((v.x = w.x ∧ v.y = w.y ∧ v.z = w.z) ∨ Far (row (diff v w)).z) := by
  have h := checked_spacing
  simp only [List.all_eq_true] at h
  unfold Small at hv hw
  have hr := h (v.x-w.x) (mem_differences.mpr (by omega))
    (v.y-w.y) (mem_differences.mpr (by omega))
    (v.z-w.z) (mem_differences.mpr (by omega))
  simpa only [separated,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,
    sub_eq_zero,diff] using hr

end TableFrequencies.Grid
