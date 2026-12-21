import CutOverlaps.RadialBands
import CutOverlaps.AngleChord

/-! Base-two log modulus and principal argument, with both
sides of the branch cut accounted for in the counting bound. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts
namespace CutOverlaps.Angles
open Components Phase

def polar : Readout ℂ Bool where
  value z i := cond i z.arg (radial z)
  tag := side
  measurable i := by
    cases i
    · exact (modulus ℂ).measurable ()
    exact Complex.measurable_arg

variable {A : Type*} [MeasurableSpace A] [Nonempty A]
    {g : A → ℂ → ℂ} {I J : Set ℂ} {r : RegularSystem g I J}
    {s : Presentation r.inner Bool} {l L R B : ℕ} {rank : Word A l → ℕ}

theorem Annulus.plane (h : Annulus s rank L R) (pos : 0 < L) (slack : 4*(R+1) ≤ B) :
    Bands polar s rank L B := by
  have two : ‖(2:ℂ)‖ = 2 := by norm_num
  refine ⟨fun G => (h.levels G).trans (Nat.mul_le_mul_right _ (by omega)),?_,
    fun y G => (h.high y G).trans (Nat.cast_le.mpr (by omega)),?_⟩
  · intro y G i
    cases i
    · exact h.log_size two pos slack y G
    have large : (4:ℝ) ≤ B := by exact_mod_cast (show 4 ≤ B by omega)
    exact (Complex.abs_arg_le_pi _).trans (Real.pi_lt_four.le.trans
      (large.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (by exact_mod_cast pos))))
  intro y G T eq tag i
  cases i
  · exact h.log_pair two slack y G T eq
  have test : side (scaled g rank G (s.point y)) = side (scaled g rank T (s.point y)) := by
    simp only [side,scaled,arg_scale]
    exact tag
  have le := arg_lipschitz (Nat.cast_nonneg _) (h.low y G) test
  have lower : 4*(R:ℝ) ≤ B := by exact_mod_cast (show 4*R ≤ B by omega)
  have bound := le.trans (mul_le_mul_of_nonneg_right lower (norm_nonneg _))
  simp only [scaled,arg_scale] at bound
  exact bound

end CutOverlaps.Angles
