import SliceOscillations.Strips.RotationLaw

/-! The folded chart can be used before any complex similarity. -/

noncomputable section
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
namespace SliceOscillations.Strips.Matrix

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Scale

def X (u v a b : ℝ) := u*a-v*b

def Y (u v a b : ℝ) := v*a+u*b

def Chart (u v : ℝ) (P Q : ℝ → Prop) : Prop :=
  ∀ (a b : ℝ), 0 < a → |b| ≤ a → P (ratio a b) → Q (ratio (X u v a b) (Y u v a b))

variable {u v : ℝ} {P Q : ℝ → Prop}

theorem positive (c : Chart u v P Q) {a b : ℝ} (p : 0 < |a|) (m : |b| ≤ |a|)
    (w : P (ratio a b)) : Q (ratio (X u v a b) (Y u v a b)) := by
  rcases lt_or_gt_of_ne (abs_pos.mp p) with h|h
  · have z := c (-a) (-b) (by linarith)
      (by rw [abs_neg,← abs_of_neg h];exact m) (by rw [Fold.neg];exact w)
    rw [show X u v (-a) (-b) = -X u v a b by unfold X;ring,
      show Y u v (-a) (-b) = -Y u v a b by unfold Y;ring,Fold.neg] at z
    exact z
  exact c a b h (by rwa [← abs_of_pos h]) w

theorem all (c : Chart u v P Q) {a b : ℝ} (p : 0 < max |a| |b|) (w : P (ratio a b)) :
    Q (ratio (X u v a b) (Y u v a b)) := by
  rcases le_total |b| |a| with h|h
  · rw [max_eq_left h] at p
    exact positive c p h w
  rw [max_eq_right h] at p
  have q := positive c (a := -b) (b := a) (by rwa [abs_neg]) (by rwa [abs_neg])
    (by rw [RotationLaw.flip];exact w)
  rw [show X u v (-b) a = -Y u v a b by unfold X Y;ring,
    show Y u v (-b) a = X u v a b by unfold X Y;ring,RotationLaw.flip] at q
  exact q

theorem twice (z : Circle) :
    Scale.slope (z * spin 2) =
    ratio (X 11753 10296 (z:ℂ).re (z:ℂ).im) (Y 11753 10296 (z:ℂ).re (z:ℂ).im) := by
  have a : ((spin 1:Circle):ℂ).re = -117/125 := by
    rw [spin,pow_one,Circle.coe_inv_eq_conj,Complex.conj_re]
    change (tiny.b / (tiny.N:ℂ)).re = _
    rw [Complex.div_ofReal_re]
    rfl
  have b : ((spin 1:Circle):ℂ).im = -44/125 := by
    rw [spin,pow_one,Circle.coe_inv_eq_conj,Complex.conj_im]
    change -(tiny.b / (tiny.N:ℂ)).im = _
    rw [Complex.div_ofReal_im,neg_div]
    rfl
  rw [show spin 2 = spin 1 * spin 1 from spin_add 1 1,← mul_assoc,RotationLaw.turn,
    Circle.coe_mul, Complex.mul_re,Complex.mul_im,a,b]
  symm
  rw [← RotationLaw.scale_ratio]
  congr 1 <;> simp only [X,Y,Fold.xStep,Fold.yStep] <;> ring

end SliceOscillations.Strips.Matrix
