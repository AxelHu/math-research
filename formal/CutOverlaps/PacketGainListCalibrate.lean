import CutOverlaps.PacketGainListPair

/-! Convert normalized coordinate separation and ordinary
bounded distortion into the scale-free hypotheses of the secant
estimate. The number of candidates enters only linearly. -/

noncomputable section
open Set MeasureTheory CutOverlaps MobiusOverlaps.Cuts
namespace DistinctPressure.PacketGain.Probe
open Cells Decision Angles Components TestGeometry

variable {A : Type*} [Nonempty A] {f : A → ℝ → ℝ} {P G : ℝ → ℝ}
    (d : Distortion.Data f Line.segment) {y z : ℝ}

variable {J : ℝ → ℝ} {B C u δ ρ r m a l : ℝ}

def comparable (C x y : ℝ) := x ≤ C*y ∧ y ≤ C*x

theorem calibrate (pc : 0 < C) (pb : 0 < B) (pu : 0 ≤ u)
    (pa : 0 ≤ a) (pl : 0 ≤ l) (pm : 0 ≤ m) (pd : 0 ≤ δ)
    {s b : ℝ} (ps : 0 ≤ s)
    (target : comparable C a s) (gate : comparable C l b)
    (disparity : comparable C r (s*m))
    (lower : u*b ≤ B*m) (upper : m ≤ u*b)
    (accuracy : B*C*ρ ≤ s*(u*b)*δ) :
    a*l*u ≤ (C^3*B)*r ∧ r ≤ C^3*(a*l)*u ∧ ρ ≤ r*δ := by
  refine ⟨?_,?_,?_⟩
  · calc
      _ ≤ C*s*(C*b)*u :=
        mul_le_mul_of_nonneg_right (mul_le_mul target.1 gate.1 pl (by positivity)) pu
      _ = C^2*s*(u*b) := by ring
      _ ≤ C^2*s*(B*m) := mul_le_mul_of_nonneg_left lower (by positivity)
      _ = C^2*B*(s*m) := by ring
      _ ≤ C^2*B*(C*r) := mul_le_mul_of_nonneg_left disparity.2 (by positivity)
      _ = _ := by ring
  · calc
      r ≤ C*(s*m) := disparity.1
      _ ≤ C*(C*a*(u*(C*l))) := mul_le_mul_of_nonneg_left
        (mul_le_mul target.2 (upper.trans (mul_le_mul_of_nonneg_left gate.2 pu))
          pm (by positivity)) pc.le
      _ = _ := by ring
  · apply le_of_mul_le_mul_left _ (mul_pos pb pc)
    calc
      _ ≤ s*(u*b)*δ := accuracy
      _ ≤ s*(B*m)*δ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left lower ps) pd
      _ = B*(s*m)*δ := by ring
      _ ≤ B*(C*r)*δ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left disparity.2 pb.le) pd
      _ = _ := by ring

include d in
theorem band_of_product (p : Spells f P) (g : Spells f G)
    (hy : y ∈ Line.segment) (pc : 0 < C) (pb : 0 < B)
    (pu : 0 ≤ u) (pm : 0 ≤ m) (pd : 0 ≤ δ)
    {s b : ℝ} (ps : 0 ≤ s)
    (target : comparable C ‖deriv P (G y)‖ s) (gate : comparable C ‖deriv G y‖ b)
    (disparity : comparable C (discrepancy J P (G y)) (s*m))
    (lower : u*b ≤ B*m) (upper : m ≤ u*b)
    (accuracy : B*C*ρ ≤ s*(u*b)*δ) :
    Band J P G y (C^3*B) (C^3) u δ ρ := by
  have e := calibrate pc pb pu (norm_nonneg _) (norm_nonneg _) pm pd ps
    target gate disparity lower upper accuracy
  have chain := deriv_comp y (p.smooth d (g.forward d hy)) (g.smooth d hy)
  refine ⟨?_,?_,e.2.2⟩
  · rw [chain,norm_mul]
    exact e.1
  rw [chain,norm_mul]
  exact e.2.1

end DistinctPressure.PacketGain.Probe
