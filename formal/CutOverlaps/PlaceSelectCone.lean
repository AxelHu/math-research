import CutOverlaps.PlaceSelectMag
import CutOverlaps.PlaceSelectEigen

noncomputable section
open Set Filter Matrix
open scoped Classical
namespace CutOverlaps.PlaceSelect


def Inside (v : Place) (C : ℝ) (z : Vec) : Prop :=
  0 < v (z 0) ∧ (2*C)*v (z 1) ≤ v (z 0)

def Outside (v : Place) (C : ℝ) (z : Vec) : Prop :=
  0 < v (z 0) ∧ v (z 1) ≤ (4*C)*v (z 0)

structure Controlled (v : Place) (C : ℝ) (X : Mat) : Prop where
  big : 1 ≤ C
  top : 0 < v (X 0 0)
  bound : mag v X ≤ C * v (X 0 0)

structure Focus (v : Place) (C : ℝ) (H : Mat) : Prop where
  top : 0 < v (H 0 0)
  bound : ∀ i j, (i ≠ 0 ∨ j ≠ 0) → (32*C*C) * v (H i j) ≤ v (H 0 0)

variable {v : Place} {C : ℝ} {X H : Mat} {z : Vec}

theorem value_lower (v : Place) (x y : ℂ) : v x ≤ v (x + y) + v y := by
  simpa only [add_neg_cancel_right,v.map_neg] using v.add_le (x+y) (-y)

theorem Inside.le (h : Inside v C z) (hc : 1 ≤ C) (i : Fin 2) : v (z i) ≤ v (z 0) := by
  fin_cases i
  · exact le_rfl
  change v (z 1) ≤ _
  exact (le_mul_of_one_le_left (v.nonneg _) (show 1 ≤ 2*C by linarith)).trans h.2

theorem Controlled.entry (s : Controlled v C X) (i j : Fin 2) :
    v (X i j) ≤ C * v (X 0 0) := mag_le.mp s.bound i j

theorem Controlled.upper (s : Controlled v C X) (h : Inside v C z) (i : Fin 2) :
    v (X.mulVec z i) ≤ 2*C*(v (X 0 0)*v (z 0)) := by
  rw [vecEntry,show 2*C*(v (X 0 0)*v (z 0)) = 2 * (C*v (X 0 0) * v (z 0)) by ring,
    two_mul]
  have hh (j) : v (X i j*z j) ≤ C*v (X 0 0)*v (z 0) := by
    rw [map_mul]
    exact mul_le_mul (s.entry i j) (h.le s.big j) (v.nonneg _)
      ((v.nonneg _).trans (s.entry i j))
  exact (v.add_le _ _).trans (add_le_add (hh 0) (hh 1))

theorem Controlled.lower (s : Controlled v C X) (h : Inside v C z) :
    v (X 0 0) * v (z 0) ≤ 2*v (X.mulVec z 0) := by
  have f := value_lower v (X 0 0 * z 0) (X 0 1 * z 1)
  rw [map_mul, map_mul] at f
  rw [vecEntry]
  linarith [mul_le_mul_of_nonneg_right (s.entry 0 1) (v.nonneg (z 1)),
    mul_le_mul_of_nonneg_left h.2 (v.nonneg (X 0 0))]

theorem Controlled.image (s : Controlled v C X) (h : Inside v C z) :
    Outside v C (X.mulVec z) := by
  constructor
  · linarith [s.lower h, mul_pos s.top h.1]
  linarith [s.upper h 1,mul_le_mul_of_nonneg_left (s.lower h)
    ((show 0 ≤ (1:ℝ) from zero_le_one).trans s.big)]

theorem Controlled.first (s : Controlled v C X) (h : Inside v C z) :
    v (X.mulVec z 0) ≤ 2 * (v (X 0 0)*v (z 0)) := by
  rw [vecEntry]
  apply (v.add_le _ _).trans
  rw [map_mul,map_mul]
  linarith [mul_le_mul_of_nonneg_right (s.entry 0 1) (v.nonneg (z 1)),
    mul_le_mul_of_nonneg_left h.2 (v.nonneg (X 0 0)),
    mul_nonneg (v.nonneg (X 0 0)) (v.nonneg (z 0))]

end CutOverlaps.PlaceSelect
