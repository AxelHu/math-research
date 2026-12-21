import CutOverlaps.DifferenceTube

/-! A fixed collection of nodes separated at the scale of the
image. The error at those nodes is allowed to be zero. -/

noncomputable section
namespace CutOverlaps.Interpolate

variable {X : Type*} {V : X → ℂ} {q : ℕ} {D b E : ℝ}
    {s : Fin (q+1) → X} {f : ℂ → ℂ}

structure Frame (V : X → ℂ) (s : Fin q → X) (D b : ℝ) : Prop where
  width : ∀ x y, dist (V x) (V y) ≤ D*b
  gaps : ∀ i j, i ≠ j → b ≤ D*dist (V (s i)) (V (s j))

theorem Frame.drop (a : Frame V s D b) : Frame V (fun i : Fin q => s i.succ) D b :=
  ⟨a.width,fun i j h => a.gaps i.succ j.succ (fun eq => h (Fin.succ_injective _ eq))⟩

theorem Frame.slope (a : Frame V s D b) (nn : 0 ≤ D) (pb : 0 < b)
    (samples : ∀ i, ‖f (V (s i))‖ ≤ E) (i : Fin q) :
    ‖dslope f (V (s 0)) (V (s i.succ))‖ ≤ 2*D*E/b := by
  rw [le_div_iff₀ pb,mul_comm _ b]
  have low := a.gaps i.succ 0 (Fin.succ_ne_zero _)
  refine (mul_le_mul_of_nonneg_right low (norm_nonneg _)).trans ?_
  rw [mul_assoc,Distortion.distance,dist_eq_norm]
  have price := (norm_sub_le _ _).trans (add_le_add (samples i.succ) (samples 0))
  exact (mul_le_mul_of_nonneg_left price nn).trans_eq (by ring)

end CutOverlaps.Interpolate
