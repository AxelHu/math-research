import CutOverlaps.GridTrace

/-! Constants for the tree comparison. A single finite K can
dominate the density bounds, reading errors, relative lengths
and leaf constant. The budget remains affine in N times the
profile drop. -/

noncomputable section
namespace CutOverlaps.Grid

def testCost (K r : ℝ) :=
  K / Real.log 2 + K + K / Real.log 2 + K*(K*r + K + K + 1 / Real.log 2)

def rawCost (K r : ℝ) := K * (K / Real.log 2 + K * (1 + testCost K r))

def constant (K : ℝ) := rawCost K 0 + K^4

theorem raw_nonneg {K : ℝ} (hk : 0 ≤ K) : 0 ≤ rawCost K 0 := by
  have := log_two_pos
  unfold rawCost testCost
  positivity

theorem constant_nonneg {K : ℝ} (hk : 0 ≤ K) : 0 ≤ constant K :=
  add_nonneg (raw_nonneg hk) (by positivity)

theorem absorb {K r : ℝ} (hk : 0 ≤ K) (hr : 0 ≤ r) :
    rawCost K r ≤ constant K * (1+r) := by
  have eq : rawCost K r = rawCost K 0 + K^4*r := by unfold rawCost testCost; ring
  rw [eq,constant]
  nlinarith only [mul_nonneg (raw_nonneg hk) hr,pow_nonneg hk 4]

end CutOverlaps.Grid
