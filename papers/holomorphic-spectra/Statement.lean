import HolomorphicSpectra

/-!
# Supporting lines, the strict interval and its endpoint slopes

The inputs of the first group are an arbitrary compact nonempty
set of rate pairs in the real plane and a fixed real cap.
The second group computes the limiting functions in Section 9.
The construction and convergence of the systems are paper proofs.
-/

#print HolomorphicSpectra.line
#print HolomorphicSpectra.capped
#print HolomorphicSpectra.pressure
#print HolomorphicSpectra.spatial
#print HolomorphicSpectra.stationary
#print HolomorphicSpectra.Strict
#print HolomorphicSpectra.Contact
#print HolomorphicSpectra.First
#print HolomorphicSpectra.Last
#print HolomorphicSpectra.Profile.trueValue
#print HolomorphicSpectra.Profile.trial
#print HolomorphicSpectra.Profile.excess

#check HolomorphicSpectra.duality
#check HolomorphicSpectra.barrier
#check HolomorphicSpectra.dichotomy
#check HolomorphicSpectra.Strict.cross
#check HolomorphicSpectra.Strict.contact
#check HolomorphicSpectra.Contact.in_hull
#check HolomorphicSpectra.Contact.value
#check HolomorphicSpectra.Contact.exact_range
#check HolomorphicSpectra.Contact.after
#check HolomorphicSpectra.Contact.quotient_value
#check HolomorphicSpectra.Contact.unique_max
#check HolomorphicSpectra.Contact.unique
#check HolomorphicSpectra.Contact.kink
#check HolomorphicSpectra.Envelope.limit
#check HolomorphicSpectra.Contact.lower
#check HolomorphicSpectra.Contact.slopes
#check HolomorphicSpectra.Profile.spatial_bound
#check HolomorphicSpectra.Profile.trial_bound
#check HolomorphicSpectra.Profile.trial_attained
#check HolomorphicSpectra.Profile.rising
#check HolomorphicSpectra.Profile.falling
#check HolomorphicSpectra.Profile.past
#check HolomorphicSpectra.Profile.peak
#check HolomorphicSpectra.Profile.quarter
#check HolomorphicSpectra.Profile.attained_quarter

open HolomorphicSpectra.CriticalParameters

#check Geometry
#check Approx
#check stability
#print axioms HolomorphicSpectra.CriticalParameters.stability

/-- Independent-reader signature: fix the profile before choosing the curves. -/
example {d r lam : ℝ} (hr : 0 < r) (hrd : r < d) (hl : 0 < lam) :
    ∃ C > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ {F B : ℝ → ℝ} {u s η a₀ a₁ ε : ℝ},
      0 ≤ ε → ε ≤ δ → Geometry F B d u s η a₀ a₁ → Approx F B d r lam η ε →
      (d-r)/lam < u ∧
      |u-d/lam| ≤ C*ε ∧ |s-lam*(d-r)/d| ≤ C*ε ∧
      |a₀-lam*r/d| ≤ C*ε ∧ |a₁-lam*(d-r)/d| ≤ C*ε :=
  stability hr hrd hl
