import PairedEntropy.Clock
import PairedEntropy.Costs

/-! The reciprocal count needs a uniform constant. Endpoint and initial constants may depend on b. -/

noncomputable section
open Finset SpreadProjections PinnedProfiles Real
open scoped Classical

namespace PairedEntropy


/-- C records the logarithm of the product bound, not a count. K is an
additive cost in the initial or terminal estimates, and may depend on b. -/
structure Budget (l m : ℕ) (n b d s q η K C X Z r t : ℝ) : Prop where
  clock : Clock l m n b
  positive : 0 < n
  eta : 0 < η
  dim : 0 ≤ d
  source_nonneg : 0 ≤ s
  source_top : s ≤ d
  direction_top : q ≤ d-1
  gap : d+13*η ≤ s+q
  blocks : d ≤ η*((l:ℝ)+4)
  polar : 2*log 2 + C ≤ (d-1+η)*b
  light : d*exp (-b) ≤ η*b
  buffer : ((l:ℝ)+4)*b ≤ n/2
  rounding : d*((l:ℝ)+4)*b+2*K ≤ η*n
  pin : K ≤ η*(m*b)
  spatial : s*(((l:ℝ)+4)*(m*b))-(1+η)*n-K ≤ X
  source_root : r ≤ d*(m*b)+K
  direction : (q-3*η)*(m*b) ≤ Z
  pin_root : t ≤ K

namespace Budget

variable {l m : ℕ} {n b d s q η K C X Z r t : ℝ}
  (U : Budget l m n b d s q η K C X Z r t)

include U

theorem spatial_income : (s-1)*n - 3*η*n ≤ X - r := by
  have hh := U.clock
  have hs := mul_le_mul_of_nonneg_left hh.floor.le U.source_nonneg
  have hu := mul_le_mul_of_nonneg_right U.source_top
    (mul_nonneg (show (0:ℝ) ≤ l+4 by positivity) hh.step.le)
  have hv := mul_le_mul_of_nonneg_right U.blocks
    (mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) hh.step.le)
  linarith only [hs,hu,hv,mul_le_mul_of_nonneg_left hh.full U.eta.le,
    U.rounding,U.spatial,U.source_root]

theorem gain : η*n ≤ defect l m (duration l m) X Z r t C d b := by
  have ht : (q-4*η)*(m*b) ≤ Z-t := by linarith only [U.direction,U.pin_root,U.pin]
  have hg := free_gap (Plan.reversed l m) rfl U.clock.step.le U.direction_top U.eta.le
    U.clock.length U.spatial_income ht U.polar U.light
  linarith! only [hg,U.clock.lost U.blocks U.eta.le,mul_le_mul_of_nonneg_right U.gap U.positive.le]

end Budget

end PairedEntropy
