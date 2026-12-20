import RealMultipliers

/-! Reader entry points for Preprint #252.

Theorem 1 includes existence and uniqueness of the fixed points,
the equivalence for real multipliers, and the additional finite-interval assertion.
The uniform estimates are separate. For Theorem 2 the finite word and common
exterior estimates below do not assume a choice of target words. Existence
of approximating rows and the thickness argument are proved in the paper.

The logarithmic threshold entries below cover the critical exponent, the
forcing inequality and its necessary length and transposition costs.
The converse construction and spectral estimates are outside this file. -/
noncomputable section
open Set
namespace RealMultipliers.Statement

variable {ι : Type*} {Ω : Set ℂ} {φ : ι → ℂ → ℂ}

/-- The original hypotheses, with no derivative bound imposed on the letters. -/
theorem family_of_data (ho : IsOpen Ω) (hc : IsConnected Ω)
    (hb : Bornology.IsBounded Ω) (ha : ∀ i, DifferentiableOn ℂ (φ i) Ω)
    (hj : ∀ i, InjOn (φ i) Ω) (hk : ∀ i, closure (φ i '' Ω) ⊆ Ω)
    (hm : ∀ p ∈ Ω, ∃ i, φ i p ≠ p) : Family Ω φ :=
  ⟨⟨ho, hc, hb⟩, fun i => ⟨fun _ hz => hk i (subset_closure (mem_image_of_mem _ hz)),
    hj i, (ha i).analyticOnNhd ho, hk i⟩, hm⟩

theorem fixed_point (F : Family Ω φ) (w : List ι) (hw : w ≠ []) :
    (∃! p, p ∈ Ω ∧ word φ w p = p) ∧
      ∀ p ∈ Ω, word φ w p = p → 0 < ‖deriv (word φ w) p‖ ∧ ‖deriv (word φ w) p‖ < 1 :=
  ⟨(F.embeds w hw).unique_fixed F.domain, fun _ hp hf =>
    ⟨norm_pos_iff.mpr (F.word_regular _ hp), (F.embeds w hw).small F.domain hp hf⟩⟩

theorem real_multipliers (F : Family Ω φ) :
    (∀ w : List ι, w ≠ [] → ∀ p ∈ Ω, word φ w p = p → (deriv (word φ w) p).im = 0) ↔
      InvariantCurve Ω (range φ) ∨ ConjugateHomothetic Ω (range φ) :=
  F.real_iff

/-- Any prescribed positive word can be linearized to obtain the finite curve. -/
theorem linearized_curve [Finite ι] (F : Family Ω φ) (R : AllReal Ω φ)
    (nh : ¬ConjugateHomothetic Ω (range φ)) (w : List ι) (hw : w ≠ [])
    {p : ℂ} (hp : p ∈ Ω) (hf : word φ w p = p) :
    ∃ h : ℂ → ℂ, AnalyticOnNhd ℂ h Ω ∧ InjOn h Ω ∧ Bornology.IsBounded (h '' Ω) ∧
      h p = 0 ∧ deriv h p = 1 ∧ (∀ z ∈ Ω, h (word φ w z) = deriv (word φ w) p * h z) ∧
      FiniteLineCurve Ω (range φ) h := by
  have A := (F.embeds w hw).attracting F.domain hp hf
  exact ⟨koenigs (word φ w) p, A.analytic, A.injective,
    (F.embeds w hw).bounded_chart F.domain hp hf, A.value, A.local_chart.2,
    fun _ hz => A.intertwines hz, F.finite_curve R nh ⟨w, hw, rfl⟩ hp hf⟩

#print axioms family_of_data
#print axioms fixed_point
#print axioms real_multipliers
#print axioms linearized_curve
#check Family.uniform_decay
#check Family.distortion

#check Family.relative_derivatives
#check Chart.exterior

section Counts
open Blocks

/-- The two reorderings in the proof preserve both kinds of counts. -/
theorem short_counts [DecidableEq ι] (f v b : List ι) {a k n j m : ℕ}
    (h : k ≤ f.length * a) (hj : j ≤ n) (hm : m ≤ k) (p q : List ι) :
    let u := p ++ shifted f v a n 0 ++ q
    let w := p ++ shifted f v a n j ++ q
    (ordinary m u).count b = (ordinary m w).count b ∧
      (cyclic m u).count b = (cyclic m w).count b ∧
      Swaps (j * (f.length * v.length)) u w := by
  obtain ⟨he, hs⟩ := aligned_periods f v h hj
  obtain ⟨ho, hc⟩ := (he.context p q).ordinary_and_cyclic hm b
  exact ⟨ho, hc, hs.context p q⟩

theorem changed_starts [DecidableEq ι] (u v : List ι) (he : u.length = v.length)
    (m : ℕ) {M : ℕ} (hm : changes u v ≤ M) :
    changes (ordinary m u) (ordinary m v) ≤ m * M ∧
    changes (cyclic m u) (cyclic m v) ≤ m * M :=
  ⟨(longer_windows he m).1.trans (Nat.mul_le_mul_left _ hm),
    (longer_windows he m).2.trans (Nat.mul_le_mul_left _ hm)⟩

#check costed_exchange
#print axioms short_counts
#print axioms changed_starts

end Counts

section Threshold

/-- The exponent is defined from actual periodic multipliers. Both the derivative
and the diameter estimates hold at this exponent. -/
theorem threshold [Finite ι] (F : Family Ω φ) :
    ∃ α : ℝ, Critical Ω φ α ∧ DiameterRate Ω φ (Real.exp (-α)) ∧
      DerivativeRate Ω φ (Real.exp (-α)) ∧
      ∀ x ∈ Ω, ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, |logMax φ x n + n*α| ≤ B :=
  F.critical_rate

#check Family.peak_attained
#check Family.cyclic_stability
#check Family.forcing
#check Family.necessary
#print axioms threshold

end Threshold

section LocalCap

/- The local cap only requires a derivative bound near the union of
the closures of the letter images. Attainment is used for the exact
periodic maximum, and is unnecessary for the three weighted estimates. -/
#check Family.at_cap
#check Family.exact_peak
#check Family.local_critical
#check Discount.Cycle.localized
#check Family.weighted_log
#check Family.weighted_forcing
#check Family.weighted_necessary

end LocalCap

section SharpExamples

/- The exact finite construction. The selected bit positions form S.
The common shuffling preserves short counts under arbitrary continuations.
The leading real term is estimated before the guard error. The complex
directions and the full prescribed-target construction are in the paper.
The lift lemmas apply to individual rectangles in the frequency argument. -/
#check Keys.padded_certificate
#check Keys.leading_sum
#check Keys.leading_lower
#check Cube.opposite
#check Cube.lift_bound
#check Cube.uniform_bound

/- The three-letter real example has the required properties on the
unit disk. Repeating whole batches and padding with a common affine word
gives every sufficiently large length. This proves both upper-endpoint laws for
any positive exponent and any fixed positive discrepancy. -/
#check Example.Parameters.family
#check Example.Parameters.slot_derivative
#check Example.Parameters.padded_gain
#check Example.Parameters.separation
#check Example.sharp_at_every_exponent
#check Example.exact_endpoints
#print Example.Sharp
#print Example.Witness
#print Determines
#print Example.ExactWindow
#print Example.Achievable
#print Example.ExactSwaps

/- For the lower endpoint replace F by R ∘ F. The matching word pair
uses a single transposition in each slot of length 2*k+3. The edit
costs are optimized both over all lengths and at each large enough
prescribed length. -/
#check Family.weighted_window
#check WeightedScale.invert
#check Family.lower_endpoint
#check Example.Slow.cap
#check Example.Slow.pair_matched
#check Example.Slow.pair_swaps
#check Example.Slow.pair_gain
#check Example.Slow.realize
#check Example.Slow.sharp
#check Example.Slow.exact_endpoints
#print Example.Slow.system
#print Example.Slow.code
#print Example.Slow.pair
#print Example.Slow.Achieves
#print LowerEndpoint
#print Example.Slow.ExactSwaps

end SharpExamples
end RealMultipliers.Statement
