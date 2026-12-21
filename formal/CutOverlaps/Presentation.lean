import CutOverlaps.CodingAccuracy
import CutOverlaps.InverseRoom

/-! The map readout and coordinates of a compact coded system.
Only one letter is used in the coding relation. Long-word
distortion follows from the extension and composition. -/

noncomputable section
open MobiusOverlaps.Cuts
namespace CutOverlaps.Phase
open Components

variable {A I X Y : Type*} [MeasurableSpace A] [MetricSpace X] [MetricSpace Y]
    {f : A → Action X}

structure Presentation (f : A → Action X) (I : Type*) where
  coding : Coding A I
  point : Path A → X
  step : ∀ x : Path A, (f (x 0)).map (point (shift 1 x)) = point x
  upper : ∀ x y i, |coding.value x i - coding.value y i| ≤ dist (point x) (point y)
  lower : ∀ x y r, 0 ≤ r → coding.within x y r → dist (point x) (point y) ≤ 2*r

namespace Presentation

variable (s : Presentation f I)

theorem word (n : ℕ) (x : Path A) :
    (multiply f n x).map (s.point (shift n x)) = s.point x := by
  induction n with
  | zero =>
    rw [Coding.shift_zero]
    rfl
  | succ n ih =>
    have a := s.step (shift n x)
    have eq : shift 1 (shift n x) = shift ((n+1:ℕ):ℤ) x := by
      funext i
      simp only [shift]
      rw [show i+1+n = i + ((n+1:ℕ):ℤ) by omega]
    rw [eq,show shift n x 0 = x n by simp [shift]] at a
    rw [multiply,Action.product_apply,a,ih]

theorem distortion {g : Extension f Y} {D : ℕ} (h : Room g D) :
    s.coding.Distortion (D+1) := by
  have grow (i : ℕ) : (2:ℝ)^(D*i) * 2 ≤ 2^((D+1)*(i+1)) := by
    rw [←pow_succ]
    exact pow_le_pow_right₀ (by norm_num) (by nlinarith)
  constructor
  · intro i x y r eq nn near j
    have same := multiply_depends g.outer i eq
    have b := h.word_lower i x (g.incl (s.point (shift i x))) (g.incl (s.point (shift i y)))
    have wy := g.word i y (s.point (shift i y))
    rw [same] at wy
    rw [g.isometry.dist_eq,g.word,wy,g.isometry.dist_eq,s.word,s.word] at b
    exact ((s.upper _ _ j).trans b).trans
      ((mul_le_mul_of_nonneg_left (s.lower _ _ r nn near) (by positivity)).trans
        (by rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right (grow i) nn))
  intro i x y r eq nn near j
  have same := multiply_depends f i eq
  have wy := s.word i y
  rw [same] at wy
  have b := (multiply f i x).contracts (s.point (shift i x)) (s.point (shift i y))
  rw [s.word,wy] at b
  have a : (2:ℝ) ≤ 2^((D+1)*(i+1)) :=
    le_trans (le_mul_of_one_le_left (by norm_num) (one_le_pow₀ (by norm_num))) (grow i)
  exact (((s.upper _ _ j).trans b).trans (s.lower _ _ r nn near)).trans
    (mul_le_mul_of_nonneg_right a nn)

end Presentation
end CutOverlaps.Phase
