import WeightedSpectrum.Envelope

/-! Three successive observations of the same point.
The entropy of the middle range is charged only on components
above the coarse report. The unused jump and the second cost
of changing the reference law are itemized separately. -/

noncomputable section

namespace WeightedSpectrum

/-- Data carried by one packet. A cost is charged on spellings,
and the information only concerns the spatial observation. -/
structure Packet where
  duration : ℝ
  cost : ℝ
  information : ℝ
  slots : ℝ
  slots_pos : 0 < slots

def Packet.defect (p : Packet) (F c : ℝ) : ℝ :=
  F * p.duration + c * p.cost - p.information

/-- A chain of nested labels from the coarse report to the
exact target. Errors are in bits, not divided by the length. -/
structure Observation (target lower actual ξ loss : ℝ) where
  coarse : ℝ
  mid : ℝ
  jump : ℝ
  tail : ℝ
  label : ℝ
  unread : ℝ
  intermediate : ℝ
  observed : ℝ
  errLabel : ℝ
  errMid : ℝ
  errTail : ℝ
  mid_nonneg : 0 ≤ mid
  tail_nonneg : 0 ≤ tail
  missing_nonneg : 0 ≤ coarse + jump
  chain : target = coarse + mid + jump + tail
  mass : coarse + lower ≤ label + errLabel
  first : label - unread + intermediate ≤ observed
  second : (1 - ξ) * mid ≤ intermediate + errMid
  last : tail ≤ (1 + 2 * ξ) * (actual - observed) + errTail
  last_error : 0 ≤ errTail
  budget : errLabel + unread + jump + errMid + errTail ≤ loss

theorem Observation.gain {target lower actual ξ loss : ℝ}
    (o : Observation target lower actual ξ loss) (hξ : 0 ≤ ξ) :
    target + lower - loss - 2 * ξ * target ≤ actual := by
  have prod : 0 ≤ 2 * ξ * (o.coarse + o.jump) + ξ * o.mid :=
    add_nonneg (mul_nonneg (by positivity) o.missing_nonneg)
      (mul_nonneg hξ o.mid_nonneg)
  have tail : (1 - 2 * ξ) * o.tail ≤ actual - o.observed + o.errTail := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 1 + 2 * ξ)
    have nonneg := mul_nonneg (sq_nonneg ξ) o.tail_nonneg
    have err := mul_nonneg hξ o.last_error
    linarith only [o.last, nonneg, err]
  rw [o.chain]
  linarith only [o.mass, o.first, o.second, tail, o.budget, prod]

/-- Quantities for reusing a packet, including the separate length
and spelling estimates. The slope estimate compares the charged
cost of the long segment with its separated entropy. -/
structure Replacement (p t : Packet) (F c γ K : ℝ) where
  n : ℝ
  copies : ℝ
  duration : ℝ
  cost : ℝ
  entropy : ℝ
  span : ℝ
  slope : ℝ
  low : ℝ
  ξ : ℝ
  errLength : ℝ
  errCost : ℝ
  errObservation : ℝ
  errSlope : ℝ
  n_pos : 0 < n
  copies_pos : 0 < copies
  ξ_nonneg : 0 ≤ ξ
  slots_eq : t.slots = copies * p.slots
  slots_bound : t.slots ≤ K * n
  target : F * duration + c * cost + γ * n ≤ min entropy duration
  length_bound :
    t.duration ≤ duration + copies * p.duration + span + errLength
  cost_bound :
    t.cost ≤ cost + copies * p.cost + slope * span + errCost
  gap : (F + c * slope - low) * span ≤ errSlope
  observations :
    Observation entropy (copies * p.information + low * span)
      t.information ξ errObservation
  budget : F * errLength + c * errCost + errObservation +
    2 * ξ * entropy + errSlope ≤ γ * n / 2

theorem Replacement.decrease {p t : Packet} {F c γ K : ℝ}
    (r : Replacement p t F c γ K) (hF : 0 ≤ F) (hc : 0 ≤ c) :
    t.defect F c ≤ r.copies * p.defect F c - γ * r.n / 2 := by
  have a := mul_le_mul_of_nonneg_left r.length_bound hF
  have b := mul_le_mul_of_nonneg_left r.cost_bound hc
  have g := r.observations.gain r.ξ_nonneg
  have target := (le_min_iff.mp r.target).1
  unfold Packet.defect
  linarith only [a, b, g, target, r.gap, r.budget]

theorem Replacement.per_slot {p t : Packet} {F c γ K : ℝ}
    (r : Replacement p t F c γ K)
    (hF : 0 ≤ F) (hc : 0 ≤ c) (hγ : 0 < γ) (hK : 0 < K) :
    t.defect F c / t.slots ≤ p.defect F c / p.slots - γ / (2 * K) := by
  have cp : 0 < r.copies := r.copies_pos
  have sp : 0 < p.slots := p.slots_pos
  have st : 0 < t.slots := t.slots_pos
  have lower : γ / (2 * K) * t.slots ≤ γ * r.n / 2 := by
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity : 0 < 2 * K)).mpr
    linarith only [mul_le_mul_of_nonneg_left r.slots_bound hγ.le]
  apply (div_le_iff₀ st).mpr
  have eq : p.defect F c / p.slots * t.slots = r.copies * p.defect F c := by
    rw [r.slots_eq]
    field_simp
  rw [sub_mul, eq]
  linarith only [lower, r.decrease hF hc]

end WeightedSpectrum
