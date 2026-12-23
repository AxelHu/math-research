import CutOverlaps.ClockPacketScaleChoice

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
open Filter Cells Angles Dictionary TestGeometry
namespace DistinctPressure.PacketGain.Clock

/-- A finite list of possible row lengths suffices, uniformly in
both the packet alphabet and the scale n. -/
theorem profile_choice {B A m : ℕ} (pB : 1 ≤ B) (pm : 0 < m)
    {ε : ℝ} (pe : 0 < ε) :
    ∃ J : ℕ, ∀ {K : Set unitInterval} (q : Source K) (n w : ℕ), 0 < n → w ≤ A*n →
      ∃ l : ℕ, m ≤ l ∧ l ≤ J ∧
        pointPrice q (l*w+B*(l*w)) ≤ pointPrice q (l*w) + pointPrice q (B*(l*w)) + ε*l*n := by
  obtain ⟨J,choose⟩ := scale_choice (C := three+A) pB pe pm
  refine ⟨J,fun {K} q n w pn cap => ?_⟩
  have p : 0 < (n:ℝ) := by positivity
  have bound (j : ℕ) (hj : m ≤ j) :
      pointPrice q (j*w) ≤ (three+A)*j*n := by
    refine (point_bound q _).trans ?_
    have le : (1:ℝ) ≤ (j:ℝ)*n := by
      exact_mod_cast (show 1 ≤ j*n from Nat.mul_pos (pm.trans_le hj) pn)
    have h := Nat.cast_le (α := ℝ) |>.mpr (Nat.mul_le_mul_left j cap)
    push_cast at h ⊢
    linarith only [h,mul_le_mul_of_nonneg_left le three_nonneg]
  obtain ⟨l,low,high,eq⟩ := choose (fun j => pointPrice q (j*w)) n p
    (fun _ => point_nonneg _ _) bound
  rw [show (B+1)*l*w = l*w+B*(l*w) by ring, Nat.mul_assoc B l w] at eq
  exact ⟨l,low,high,eq⟩

variable {K : Set unitInterval} (q : Source K)

def Balanced (B w l : ℕ) (e : ℝ) : Prop :=
  pointPrice q (l*w+B*(l*w)) ≤ pointPrice q (l*w) + pointPrice q (B*(l*w)) + e

theorem balanced_row {B A m : ℕ} (pB : 1 ≤ B) (pm : 0 < m)
    {ε : ℝ} (pe : 0 < ε) :
    ∃ J : ℕ, ∀ {K : Set unitInterval} (q : Source K) (n w : ℕ), 0 < n → w ≤ A*n →
      ∃ l : ℕ, m ≤ l ∧ l ≤ J ∧ Balanced q B w l (ε*l*n) :=
  profile_choice pB pm pe

theorem cheaper {V : Type} (L : q.A → V) {v w : ℕ} (h : v ≤ w) :
    FromLeft q L w ≤ FromLeft q L v :=
  entropy_mono _ MeasurableSet.univ _ (location_refines q.model h)

end DistinctPressure.PacketGain.Clock
