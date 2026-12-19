import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! The coefficient in the normalized comparison of adjacent secant
averages. All formulas are polynomial after the positive scales are fixed.
A tie of secants is counted as a failure. -/

noncomputable section
namespace TableFrequencies

def jump (l : ℝ) := (2*l+1)/3

def secondMoment (m w : ℝ) := m^2 + w^2/12

def thirdMoment (m w : ℝ) := m^3 + m*w^2/4

def covariance (m w : ℝ) := thirdMoment m w - m * secondMoment m w

def rightCenter (l d : ℝ) := d-l/2

def leftCenter (l d : ℝ) := d-l-1/2

theorem second_difference (l d : ℝ) :
    secondMoment (leftCenter l d) 1 - secondMoment (rightCenter l d) l =
      (l+1)*(jump l-d) := by
  unfold secondMoment leftCenter rightCenter jump
  ring

theorem third_at_jump (l : ℝ) :
    thirdMoment (rightCenter l (jump l)) l - thirdMoment (leftCenter l (jump l)) 1 =
      (l+1)*(l^2+l+1)/12 := by
  unfold thirdMoment leftCenter rightCenter jump
  ring

theorem covariance_at_jump (l : ℝ) :
    covariance (rightCenter l (jump l)) l - covariance (leftCenter l (jump l)) 1 =
      (l+1)*(l^2+l+1)/36 := by
  unfold covariance thirdMoment secondMoment leftCenter rightCenter jump
  ring

/-- Here `a` stands for the reciprocal of the limiting peak and
`b` for the logarithmic derivative of the mass at that peak. -/
def bias (l H a b : ℝ) := H + (l^2+l+1)*(a+2*b)/18

theorem combine_moments (l H a b : ℝ) :
    (l+1)*H + (2*a/3 + b) *
      (thirdMoment (rightCenter l (jump l)) l - thirdMoment (leftCenter l (jump l)) 1) +
      b * (covariance (rightCenter l (jump l)) l - covariance (leftCenter l (jump l)) 1) =
        (l+1)*bias l H a b := by
  rw [third_at_jump, covariance_at_jump]
  unfold bias
  ring

theorem bias_pos {l H a b : ℝ} (hl : 0 ≤ l) (hH : 0 ≤ H)
    (ha : 0 < a) (hb : 0 ≤ b) : 0 < bias l H a b := by
  unfold bias
  positivity

theorem bias_strict {l m : ℝ} (H : ℝ) {a b : ℝ} (hl : 0 ≤ l)
    (hm : l < m) (ha : 0 < a) (hb : 0 ≤ b) : bias l H a b < bias m H a b := by
  have h : 0 < (m-l)*(m+l+1)*(a+2*b) := by
    have hm' : 0 < m := hl.trans_lt hm
    have hml : 0 < m-l := sub_pos.mpr hm
    positivity
  unfold bias
  linarith only [h]

/-- A normalized error estimate resolves the limiting equality as well
as a nonzero interval to its right. -/
theorem failure_sandwich {d q v η B c C : ℝ}
    (h : |v-(q-d+B)| ≤ η) (hl : c+η < B) (hu : B+η < C) :
    (q+C ≤ d → v < 0) ∧ (v ≤ 0 → q+c < d) := by
  obtain ⟨h₁, h₂⟩ := abs_le.mp h
  exact ⟨fun hd => by linarith only [hd,hu,h₂], fun hv => by linarith only [hv,hl,h₁]⟩

/-- Two comparisons with a coincident linear threshold are ordered by
the first nonconstant coefficient when their error intervals separate. -/
theorem coincident_order {r s v w η θ : ℝ}
    (h : |v-r| ≤ η) (h' : |w-s| ≤ θ) (hgap : r+η < s-θ) :
    v < w ∧ (w ≤ 0 → v ≤ 0) := by
  have hvw : v < w := by
    linarith only [(abs_le.mp h).2,(abs_le.mp h').1,hgap]
  exact ⟨hvw, fun hw => hvw.le.trans hw⟩

end TableFrequencies
