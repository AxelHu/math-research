import DistinctPressure.PressureWeights

/-! Arithmetic of the low, middle and high precision information bounds.
All logarithmic quantities are in bits. The input records the three
separate estimates before summing. In particular the increment on the
right of the tail estimate starts at exactly the information used for
the first two ranges. -/

noncomputable section
namespace DistinctPressure.Defect

/-- Numerical statistics of a fixed finite packet law with marked slots. -/
structure Packet where
  slots : ℕ
  slots_pos : 0 < slots
  information : ℝ
  lyapunov : ℝ

def Packet.defect (Q : Packet) (D : ℝ) : ℝ := D * Q.lyapunov - Q.information

def Packet.perSlot (Q : Packet) (D : ℝ) : ℝ := Q.defect D / Q.slots

/-- Data at one candidate length n. The actual fine label entropies are
coarse, middle and high, in increasing order of precision. -/
structure Reading where
  width : ℝ
  eta : ℝ
  coarse : ℝ
  middle : ℝ
  high : ℝ
  label : ℝ
  posterior : ℝ
  conditionalGain : ℝ
  partialInfo : ℝ
  error : ℝ

/-- Scalar inputs from the three tests and the loss comparison.
H and L denote the target entropy and its mean contraction loss.
K is the worst loss of one original letter. Each unapportioned
remainder is bounded by the same nonnegative quantity error. -/
structure LocalTests (x : Reading) (Q T : Packet) (n m : ℕ)
    (D L K ε δ ξ : ℝ) : Prop where
  error_nonneg : 0 ≤ x.error
  width_budget : x.eta * x.width ≤ δ * n
  coarse_nonneg : 0 ≤ x.coarse
  coarse_le_middle : x.coarse ≤ x.middle
  middle_le_high : x.middle ≤ x.high
  label_gain :
    x.coarse + (D - x.eta) * x.width + m * Q.information ≤ x.label + x.error
  label_loss : x.posterior ≤ 3 * δ * n + x.error
  middle_test :
    (1 - ξ) * (x.middle - x.coarse) ≤ x.conditionalGain + x.error
  chain : x.label - x.posterior + x.conditionalGain ≤ x.partialInfo
  partial_le : x.partialInfo ≤ T.information
  cost :
    T.lyapunov ≤ L + m * Q.lyapunov + x.width + 7 * ε * n * K + x.error

/-- The two additional inputs are supplied by finite window selection
and by the integrated tail bound, respectively. -/
structure Bounds (x : Reading) (Q T : Packet) (n m : ℕ)
    (D H L K ε δ ξ : ℝ) : Prop extends LocalTests x Q T n m D L K ε δ ξ where
  short_gap : x.high - x.middle ≤ δ * n
  tail :
    H - x.high ≤ (1 + 2 * ξ) * (T.information - x.partialInfo) + x.error

variable {x : Reading} {Q T : Packet} {n m : ℕ} {D H L K M ε δ ξ g : ℝ}

namespace Bounds

theorem tail_credit (h : Bounds x Q T n m D H L K ε δ ξ)
    (hξ : 0 ≤ ξ) (hξ1 : ξ ≤ 1/2) :
    (1 - 2*ξ) * (H - x.high) ≤ T.information - x.partialInfo + x.error := by
  have hmul := mul_le_mul_of_nonneg_left h.tail (show 0 ≤ 1 - 2*ξ by linarith)
  have hp := mul_nonneg (sq_nonneg ξ) (sub_nonneg.mpr h.partial_le)
  have he := mul_nonneg hξ h.error_nonneg
  linarith only [hmul, hp, he]

/-- No information at the crossover scale occurs twice. -/
theorem joined (h : Bounds x Q T n m D H L K ε δ ξ)
    (hξ : 0 ≤ ξ) (hξ1 : ξ ≤ 1/2) (hsize : H ≤ M * n) :
    H + m * Q.information + (D - x.eta) * x.width -
      (4 * δ + 2 * ξ * M) * n - 4 * x.error ≤ T.information := by
  have htail := h.tail_credit hξ hξ1
  have hdiscount :
      ξ * (x.middle - x.coarse) + 2 * ξ * (H - x.high) ≤ 2 * ξ * M * n := by
    have hmiddle : 0 ≤ x.high := by
      exact le_trans h.coarse_nonneg (le_trans h.coarse_le_middle h.middle_le_high)
    have hb := mul_le_mul_of_nonneg_left hsize hξ
    have hc := mul_nonneg hξ h.coarse_nonneg
    have hh := mul_nonneg hξ hmiddle
    have hm := mul_le_mul_of_nonneg_left h.middle_le_high hξ
    linarith only [hb, hc, hh, hm]
  linarith only [h.label_gain, h.label_loss, h.middle_test, h.chain, htail, h.short_gap,
    hdiscount]

/-- The cost of the six short powers and the clock is bounded together.
The packet loss and the information credit use the very same m. -/
theorem defect_bound (h : Bounds x Q T n m D H L K ε δ ξ)
    (hD : 0 ≤ D) (hD1 : D ≤ 1) (hK : 0 ≤ K) (hε : 0 ≤ ε)
    (hξ : 0 ≤ ξ) (hξ1 : ξ ≤ 1/2) (hsize : H ≤ M * n)
    (hgain : g * n ≤ H - D * L) :
    T.defect D ≤ m * Q.defect D - g * n +
      (7 * ε * K + 5 * δ + 2 * ξ * M) * n + 5 * x.error := by
  have hgain' := h.joined hξ hξ1 hsize
  have hcost := mul_le_mul_of_nonneg_left h.cost hD
  have hrest : D * (7 * ε * n * K + x.error) ≤ 7 * ε * n * K + x.error :=
    mul_le_of_le_one_left (add_nonneg (by positivity) h.error_nonneg) hD1
  unfold Packet.defect
  linarith only [hcost, hrest, h.width_budget, hgain', hgain]

/-- At the chosen length the common little-oh bound only has to be at
most one thirtieth of the target surplus. -/
theorem defect_drop (h : Bounds x Q T n m D H L K ε δ ξ)
    (hD : 0 ≤ D) (hD1 : D ≤ 1) (hK : 0 ≤ K) (hε : 0 ≤ ε)
    (hξ : 0 ≤ ξ) (hξ1 : ξ ≤ 1/2) (hsize : H ≤ M * n)
    (hgain : g * n ≤ H - D * L)
    (hbudget : 7 * ε * K + 5 * δ + 2 * ξ * M ≤ g / 3)
    (herr : x.error ≤ g / 30 * n) :
    T.defect D ≤ m * Q.defect D - g * n / 2 := by
  have ht := h.defect_bound hD hD1 hK hε hξ hξ1 hsize hgain
  have hb := mul_le_mul_of_nonneg_right hbudget (Nat.cast_nonneg n)
  linarith only [ht, hb, herr]

end Bounds
end DistinctPressure.Defect
