import DistinctPressure.Products

/-!
# Packet tests on the actual set of distinct products

One can equip the support with the uniform metric pulled back along a
common inner composition. This metric is permitted to vary with n and
with the old packet. No uniform lower bound for distances is assumed.
-/

noncomputable section
namespace DistinctPressure.Scale

open Defect

variable {α : Type*} [Monoid α] {S : Pressure.System α} {n m J : ℕ}
  {θ D C ζ : ℝ} {p : α → ℝ} {Q T : Packet} {x : ℕ → Reading} {A : ℝ → ℝ}

/-- Analytic hypotheses for a row and the finite list of middle tests.
The coarse and fine scores refer to the metric labels on the same support. -/
structure Trials (S : Pressure.System α) (p : α → ℝ) (Q T : Packet)
    (n m J : ℕ) [MetricSpace (Support S n)] (D θ ζ C : ℝ)
    (A : ℝ → ℝ) (x : ℕ → Reading) : Prop where
  mono : Monotone A
  budget : ∀ t, A t ≤ T.information
  test : ∀ j < J, LocalTests (x j) Q T n m D
    (Pressure.meanLoss (S.maps n) p S.scale) (-Pressure.bits S.lo) θ θ θ
  middle : ∀ j < J, (x j).middle =
    score (law S n p) ((S.letters.card : ℝ) ^ n) (Defect.resolution n j / 8)
  high : ∀ j < J, (x j).high =
    score (law S n p) ((S.letters.card : ℝ) ^ n) (2 * Defect.resolution n j)
  observed : ∀ j < J, (x j).partialInfo = A (Defect.resolution n j / 2)
  rows : ∃ b : ℝ, 0 ≤ b ∧ b ≤ 1 ∧ b ≤ (((S.letters.card : ℝ) ^ 2 * 8) ^ n)⁻¹ ∧
    ∀ t : ℝ, n ≤ t →
      Nonempty (RowTest (law S n p) A ((S.letters.card : ℝ) ^ n) b θ ζ C t)

theorem Trials.scales [MetricSpace (Support S n)] {s : ℕ} {q : ℝ}
    (tr : Trials S p Q T n m J D θ ζ C A x)
    (ht : S.Target n p) (hn : 0 < n) (hθ : 0 < θ) (hθ' : θ < 1/2)
    (hm : Margins θ s q ζ) (hC : 0 ≤ C) :
    ScaleTests A (score (law S n p) ((S.letters.card : ℝ) ^ n)) x Q T n m J D
      (Pressure.entropy (S.maps n) p) (Pressure.meanLoss (S.maps n) p S.scale)
      (-Pressure.bits S.lo) θ θ θ (2 * C)
      (2 * ((8 : ℝ) ^ n)⁻¹ / Real.log 2) 1 := by
  letI := support_nonempty S n
  have hM : (0 : ℝ) < S.letters.card := by exact_mod_cast S.nonempty.card_pos
  have hp := law_positive ht
  have hp' := law_total ht
  have hR := pow_pos hM n
  rw [← law_entropy]
  refine ⟨score_mono hp hR, score_bounds hp hp' _, by positivity, ?_, tr.test,
    tr.middle, tr.high, tr.observed, ?_⟩
  · have := Pressure.log_two_pos
    positivity
  obtain ⟨b, hb, hb', hsmall, obs⟩ := tr.rows
  rw [mul_one]
  exact guarded_dyadic_tail hn hM hp hp' (support_card S n) tr.mono tr.budget
    hθ hθ' hm hC hb hb' hsmall obs

end DistinctPressure.Scale
