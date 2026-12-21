import ReflectedPins.Active

/-! Flat intervals and the endpoints of the support follow from continuity and monotonicity. -/

noncomputable section
open Set Filter
open scoped Classical

namespace ReflectedPins


namespace Counter

variable {M : ℝ → ℝ} (C : Counter M)
include C

theorem gap {x y : ℝ} (hx : x ∈ clock) (hy : y ∈ clock) (hxy : x ≤ y)
    (empty : ∀ z ∈ active M, x < z → z < y → False) : M x = M y := by
  refine le_antisymm (C.mono hx hy hxy) (le_of_not_gt ?_)
  intro h
  obtain ⟨z,hz,hz'⟩ := C.inside hx hy hxy h
  exact empty z hz hz'.1 hz'.2

theorem nonempty (h : 0 < M 1) : (active M).Nonempty := by
  obtain ⟨u,hu,_⟩ := C.inside ⟨le_rfl,zero_le_one⟩ ⟨zero_le_one,le_rfl⟩
    zero_le_one (C.zero.trans_lt h)
  exact ⟨u,hu⟩

theorem start {u : ℝ} (h : IsLeast (active M) u) : M u = 0 := by
  have he := C.gap ⟨le_rfl,zero_le_one⟩ h.1.1 h.1.1.1 (fun _ hz _ hl => hl.not_ge (h.2 hz))
  exact he.symm.trans C.zero

theorem finish {u : ℝ} (h : IsGreatest (active M) u) : M u = M 1 :=
  C.gap h.1.1 ⟨zero_le_one,le_rfl⟩ h.1.1.2 (fun _ hz hl _ => hl.not_ge (h.2 hz))

theorem halted {u : ℝ} (h : IsGreatest (active M) u) : M (2*u) = M 1 := by
  have hu : u ≤ 2*u := by linarith only [h.1.1.1]
  have hw : 2*u ∈ clock := ⟨h.1.1.1.trans hu,by linarith only [C.half h.1]⟩
  exact le_antisymm (C.mono hw ⟨zero_le_one,le_rfl⟩ hw.2)
    ((C.finish h).symm.le.trans (C.mono h.1.1 hw hu))

end Counter

end ReflectedPins
