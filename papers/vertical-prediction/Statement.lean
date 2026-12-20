import VerticalPrediction

/-! Main verified statements of Preprint 286. -/

open VerticalPrediction MeasureTheory Filter

example {R S : Type*} [Fintype R] [Fintype S] {A : Matrix R S ℂ} {b D : ℝ}
    (hb : 0 ≤ b) (ha : passes A b) (V : Matrix R S ℂ)
    (hr : ∀ r, energy (V r) ≤ D) (hc : ∀ s, energy (fun r => V r s) ≤ D) :
    ‖correlation A V‖ ≤ b * D * V.rank :=
  correlation_bound hb ha V hr hc

example {z : ℂ} {J k : ℕ} {v : ℕ → ℂ} (hz : z ^ (2 ^ (k+6)) = -1)
    (hJ : 2 ^ (k+7) ∣ J) (hpos : 0 < J)
    (hc : 68 * (∑ j ∈ Finset.range (2*J), (‖v j‖ - ‖phase z j - 1‖)^2) ≤ J) :
    2 ^ (k+7) ≤ 3200 * (hankel J v).rank ^ 2 :=
  denominator_bound hz hJ hpos hc

example {B : Type*} [Fintype B] {d : B → ℕ}
    {K t l M : ℕ} {a b : ℤ} {w : B → ℂ} {u base : ℕ → ℂ}
    (hK : K = t+l) (ht : 6 ≤ t) (hr : 3200 * (∑ i, d i)^2 ≤ 2^t)
    (hu : ∀ j, ‖u j‖ = 1) (ha : fits K M d w u base a) (hb : fits K M d w u base b) :
    a % (2^l) = b % (2^l) :=
  fits_unique hK ht hr hu ha hb

example {μ : Measure ℝ} [IsFiniteMeasure μ] {d : Decoder}
    (h : MeasurePreserving (shift 1) μ μ) (hs : Summable (mistakes μ d)) :
    ∃ S : Set ℝ, S.Countable ∧ μ Sᶜ = 0 :=
  decoder_atomic h hs

example {μ : Measure ℝ} [IsFiniteMeasure μ]
    (h : MeasurePreserving (shift 1) μ μ) (p : ℕ → Forecast)
    (hs : Summable (fun n => (p n).risk μ n)) :
    ∃ S : Set ℝ, S.Countable ∧ μ Sᶜ = 0 :=
  summable_risk_atomic h p hs

/- The certificate records genuine joint eigenfunctions and the two
analytic transfer bounds. Its existence is proved in the paper. -/
example {μ : Measure ℝ} [IsFiniteMeasure μ] {e : ℕ → ℝ} {a C B : ℝ}
    (ha : 1/3 < a) (hc : 0 ≤ C) (hB : 0 ≤ B) (he0 : e 0 = 1)
    (hn : ∀ i, 0 ≤ e i) (he : ∀ i, e i ≤ C / ((i:ℝ)+1)^(2*a))
    (cert : ∀ t : ℝ, 1 < t → t < 3/2 → ∀ᶠ n : ℕ in atTop,
      Nonempty (Certificate μ e B n ⌈(n:ℝ)^t⌉₊)) :
    ∃ S : Set ℝ, S.Countable ∧ μ Sᶜ = 0 :=
  one_third_atomic ha hc hB he0 hn he cert

#print axioms VerticalPrediction.correlation_bound
#print axioms VerticalPrediction.denominator_bound
#print axioms VerticalPrediction.fits_unique
#print axioms VerticalPrediction.mistake_tail
#print axioms VerticalPrediction.decoder_atomic
#print axioms VerticalPrediction.summable_risk_atomic
#print axioms VerticalPrediction.light_budget
#print axioms VerticalPrediction.heavy_budget
#print axioms VerticalPrediction.Forecast.transfer
#print axioms VerticalPrediction.Certificate.risk_bound
#print axioms VerticalPrediction.certified_atomic
#print axioms VerticalPrediction.one_third_atomic
