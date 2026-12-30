module

public import OrderedGluing.Rect
public import Mathlib.Data.ZMod.Basic

@[expose] public section

/-!
# A shorter witness for the continuously varying phase

The specified six-letter relation needs eight letters in the paper.
For this particular family of phases a different relation suffices.
It has four letters and gives the same cubic phase.
-/

noncomputable section

namespace OrderedPhases.Power.Six

abbrev F := ZMod 3
abbrev X := F × F × F
abbrev J := {j : F × F // j.1 ≠ j.2}

def readout (j : J) (x : X) : F := x.1 + j.val.1 * x.2.1 + j.val.2 * x.2.2

def phase (z : Circle) (x : X) : Circle := z ^ x.1.val

def short : Word X := [((2,1,2), (1,0,0)), ((2,2,1), (0,0,0))]

theorem valid : Cancels readout short := by
  apply Rectangle.cancels
  unfold Rectangle
  decide

theorem value_short (z : Circle) : readWord (phase z) short = z^3 := by
  change z^2 * (z^1)⁻¹ * (z^2 * (z^0)⁻¹ * 1) = z^3
  rw [pow_zero, inv_one, mul_one, mul_one, pow_one, pow_two, mul_inv_cancel_right]
  rw [← pow_two]
  exact (pow_succ' z 2).symm

theorem two_gluings : Glues readout short 2 := four_letters _ valid rfl

theorem decay {I : Type} [Fintype I] [DecidableEq I] (μ : I → Law X) (z : I → Circle)
    {τ : ℝ} (ht : 0 < τ) (hm : ∀ i x, τ ≤ (μ i).mass x) :
    joint readout μ (fun i => phase (z i)) ≤
      Real.exp (-(τ^4 / 128) * ∑ i, chord (z i ^ 3)^2) := by
  simpa only [value_short] using
    four_letter_decay readout μ (fun i => phase (z i)) valid rfl ht hm

end OrderedPhases.Power.Six
