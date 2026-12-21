import CutOverlaps.DifferenceNodes

/-! Normalize the diameter and the separation of every image
of the same fixed nodes by a single derivative magnitude. -/

noncomputable section
open Set Metric MobiusOverlaps.Cuts
namespace CutOverlaps.Interpolate
open Components

variable {A : Type*} {g : A → ℂ → ℂ} {I : Set ℂ}
    (d : Distortion.Data g I) {m : ℕ} {w : Path A}

def pull (g : A → ℂ → ℂ) (m : ℕ) (w : Path A) (x : I) :=
  composeMaps g m w x

def unit (g : A → ℂ → ℂ) (z : I) (m : ℕ) (w : Path A) :=
  ‖deriv (composeMaps g m w) z‖

theorem scale (z x y : I) (m : ℕ) (w : Path A) :
    dist (pull g m w x) (pull g m w y) ≤
      d.maximum^2*unit g z m w*dist x y ∧
    unit g z m w*dist x y ≤ d.maximum^2*dist (pull g m w x) (pull g m w y) := by
  have nn := zero_le_one.trans d.large
  obtain ⟨hi,lo⟩ := d.bilipschitz m w y.property x.property
  have bound := d.derivatives m w z.property y.property
  constructor
  · refine hi.trans ?_
    rw [Subtype.dist_eq,sq,mul_assoc d.maximum d.maximum]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left bound.upper nn) dist_nonneg
  rw [Subtype.dist_eq,unit,sq,mul_assoc d.maximum d.maximum]
  exact (mul_le_mul_of_nonneg_right bound.lower dist_nonneg).trans
    ((mul_assoc _ _ _).le.trans (mul_le_mul_of_nonneg_left lo nn))

theorem bounds (z : I) (m : ℕ) (w : Path A) :
    0 < unit g z m w ∧ unit g z m w ≤ d.ρ^m ∧ unit g z m w ≤ 1 := by
  have high := d.derivative_upper m w z.property
  exact ⟨pos_of_mul_pos_right (zero_lt_one.trans_le (d.derivative_lower m w z.property))
    (pow_nonneg (zero_le_one.trans d.big) _),high,
    high.trans (pow_le_one₀ d.small.1.le d.small.2.le)⟩

end CutOverlaps.Interpolate
