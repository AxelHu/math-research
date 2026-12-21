import SecantThresholds

/-! Three integer-scale conclusions in Section 3 of preprint 179. -/

namespace SecantThresholdsStatements

open SecantThresholds Filter Topology Real

variable {X J : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
variable (O : Orbit X J)

/-- The two basic finite inequalities, including a single ball and the full table. -/
example (m n : ℕ) (j : J) (T : Finset X) (ht : Table (O.test j) (m + n) T) :
    (∀ x : X, (localTable T m x).card ≤ O.B m * O.A n) ∧
    O.A (m + n) ≤ O.B m * O.A m * O.A n :=
  ⟨O.ball_bound ht, O.subproduct m n⟩

/-- Both limits are the infimum of the log cost of a block divided by its length. -/
example (hz : Tendsto (fun n => log (O.B n : ℝ) / (n : ℝ)) atTop (𝓝 0)) :
    let L := sInf {z : ℝ | ∃ n : ℕ, 0 < n ∧
      z = (log (O.A n : ℝ) + log (O.B n : ℝ)) / (n : ℝ)}
    Tendsto (fun n => log (O.A n : ℝ) / (n : ℝ)) atTop (𝓝 L) ∧
    Tendsto (fun n => log (O.M n : ℝ) / (n : ℝ)) atTop (𝓝 L) :=
  O.limits hz

/-- The same table gives the empirical mass estimate at every coarser scale. -/
example (hz : Tendsto (fun n => log (O.B n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    {s : ℝ} (hs : 0 ≤ s) (hsL : s < O.L) (N : ℕ) :
    ∃ (t : ℕ) (j : J) (T : Finset X), N < t ∧
      (∀ x ∈ T, ∀ y ∈ T, x ≠ y → O.test j x y ∧ exp (-(t : ℝ)) ≤ dist x y) ∧
      T.card = O.A t ∧ ∀ m ≤ t, ∀ x : X,
        ((localTable T m x).card : ℝ) / T.card ≤ (O.B m : ℝ) * exp (-s * m) :=
  O.record_tables hz hs hsL N

end SecantThresholdsStatements
