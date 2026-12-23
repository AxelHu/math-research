import CutOverlaps.PlaceSelectComplexShift

noncomputable section
open Set Filter Matrix
open scoped Classical
namespace CutOverlaps.PlaceSelect

open scoped ComplexConjugate
namespace Twist

variable {a b : ℂ} {X B : Mat}

theorem box (ha : a ≠ 0) (hb : b ≠ 0) (large : 1 < ‖a/b‖) (nr : (a/b).im ≠ 0)
    (full : ∀ i j, B i j ≠ 0) (u : B.det ≠ 0) (x : X.det ≠ 0)
    {f g : Form} (nf : f ≠ 0) (ng : g ≠ 0) :
    ∃ k ≤ 1, ∃ i < 9, ∃ j < 45,
      let H := packet (diag2 a b) B k i j
      ((X*H).trace^2).im ≠ 0 ∧ f H ≠ 0 ∧ g H ≠ 0 := by
  have ne : a ≠ b := by
    rintro rfl
    simp [div_self hb] at large
  obtain ⟨k,hk,z⟩ := shift ne full x
  have k0 := regular_diag ha hb
  have ok : (front (diag2 a b) B k).det ≠ 0 :=
    nonsing (nonsing (reg_pow k0 _) u) (reg_pow k0 _)
  have zy : off (front (diag2 a b) B k * X) := by
    have p := shifted ha hb z (54-k)
    simpa only [front,mul_assoc] using p
  obtain ⟨i,hi,j,hj,a1,b1,c1⟩ := choose_pair large nr full (nonsing ok x) zy
    (left_ne ok (dual_ne nf)) (left_ne ok (dual_ne ng))
  have le : i+j ≤ 54-k := by omega
  rw [sample_packet ha hb _ _ le] at a1 b1 c1
  exact ⟨k,hk,i,hi,j,hj,a1,by rw [as_trace];exact b1,by rw [as_trace];exact c1⟩

end Twist

end CutOverlaps.PlaceSelect
