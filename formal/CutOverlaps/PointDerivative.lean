import CutOverlaps.Lyapunov
import CutOverlaps.UniformDrift

/-! The partial sums in the ergodic estimate are the logarithms
of derivatives at the true terminal points, with no error term. -/

noncomputable section
open Set MobiusOverlaps.Cuts
namespace CutOverlaps.Phase.Presentation
open Components Angles

variable {A 𝕜 K : Type*} [MeasurableSpace A] [RCLike 𝕜]
    {g : A → 𝕜 → 𝕜} {I J Z : Set 𝕜} {r : RegularSystem g I J}
    (s : Presentation r.inner K)

theorem step_at (x : Path A) (n : ℕ) :
    g (x n) (s.point (shift ((n+1:ℕ):ℤ) x)) = (s.point (shift n x):𝕜) := by
  have eq := s.step (shift n x)
  have next : shift 1 (shift n x) = shift ((n+1:ℕ):ℤ) x := by
    funext i
    simp only [shift]
    congr 1
    omega
  rw [next,show shift n x 0 = x n by simp [shift]] at eq
  exact congrArg Subtype.val eq

theorem speed_step (x : Path A) (n : ℕ) :
    s.speed ((shift 1)^[n] x) =
      bits ‖deriv (g (x n)) (s.point (shift ((n+1:ℕ):ℤ) x))‖ := by
  rw [shift_iterate,mul_one,speed,show shift n x 0 = x n by simp [shift]]
  simp only [Nat.cast_succ,shift_add,Function.comp_apply]

variable [CompactSpace I] [Fintype A] [Nonempty A]
    (d : Distortion.Data g Z) (live : Z.Nonempty) (sub : Z ⊆ I)

include d live sub in
theorem exact_sum (x : Path A) (n : ℕ) :
    Drift.total (shift 1) s.speed n x =
      bits ‖deriv (composeMaps g n x) (s.point (shift n x))‖ := by
  induction n with
  | zero => simp [Drift.total,composeMaps,bits]
  | succ n ih =>
    have hy := Distortion.in_core s d.compact live sub d.forward (shift n x)
    have hz := Distortion.in_core s d.compact live sub d.forward (shift ((n+1:ℕ):ℤ) x)
    have one := pos_of_mul_pos_right (zero_lt_one.trans_le (d.derivative_lower n x hy))
      (pow_nonneg (zero_le_one.trans d.big) n)
    have two := (inv_pos.mpr (zero_lt_one.trans_le d.big)).trans_le
      (s.derivative_range d live sub (shift ((n+1:ℕ):ℤ) x) (x n)).1
    unfold Drift.total at ih ⊢
    rw [Finset.sum_range_succ,ih,s.speed_step,composeMaps,
      deriv_comp _ (d.derivative n x (d.forward _ hz)) (d.diff _ _ hz),s.step_at,
      norm_mul,bits,bits,bits,Real.log_mul one.ne' two.ne',neg_add,add_div]

end CutOverlaps.Phase.Presentation
