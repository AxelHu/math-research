import ChainDynamics.Potential
import ChainDynamics.Distance
import ChainDynamics.Limit

/-! The remaining mass that can ever move is bounded by the mass
currently off *any* chain, with a rank-dependent factor. This yields a
uniform inverse-time estimate for convergence in total variation. -/

noncomputable section

namespace AnalyticSpectrum.Uncross

open MeasureTheory Finset

variable {X : Type*} [Lattice X] [MeasurableSpace X]

namespace Operations

variable (op : Operations X) (μ : ProbabilityMeasure X)

theorem remaining_nonneg (n : ℕ) : 0 ≤ op.remaining μ n :=
  tsum_nonneg fun _ => op.crossing_nonneg μ _

theorem remaining_step (hs : Summable (op.crossingProbability μ)) (n : ℕ) :
    op.remaining μ n = op.crossingProbability μ n + op.remaining μ (n + 1) := by
  have h := hs.sum_add_tsum_nat_add n
  have h' := hs.sum_add_tsum_nat_add (n + 1)
  rw [sum_range_succ] at h'
  unfold remaining
  linarith only [h, h']

theorem potential_drop {f : X → ℝ} (hi : Test f) (hm : MeasurableSet (crossings X))
    (hc : ∀ z, bit (crossings X) z ≤ -change f z) :
    ((μ : Measure X).prod (μ : Measure X)).real (crossings X) ≤
      2 * ((∫ x, f x ∂(μ : Measure X)) - ∫ x, f x ∂(op.uncross μ : Measure X)) := by
  obtain ⟨hint, he⟩ := op.change_formula μ hi
  have hb : Integrable (bit (crossings X)) ((μ : Measure X).prod (μ : Measure X)) :=
    (integrable_const _).indicator hm
  have hu := integral_mono hb hint.neg (show bit (crossings X) ≤ -change f from hc)
  change (∫ z, bit (crossings X) z ∂(μ : Measure X).prod (μ : Measure X)) ≤
      (∫ z, -change f z ∂(μ : Measure X).prod (μ : Measure X)) at hu
  rw [bit_mass hm, integral_neg, he] at hu
  linarith

theorem remaining_le_potential {f : X → ℝ} (hi : Test f) (hm : MeasurableSet (crossings X))
    (h₀ : ∀ x, 0 ≤ f x) (hc : ∀ z, bit (crossings X) z ≤ -change f z) (n : ℕ) :
    op.remaining μ n ≤ 2 * (∫ x, f x ∂(op.iterate μ n : Measure X)) := by
  have h (k : ℕ) : (∑ i ∈ range k, op.crossingProbability μ (i + n)) +
      2 * (∫ x, f x ∂(op.iterate μ (k + n) : Measure X)) ≤
      2 * (∫ x, f x ∂(op.iterate μ n : Measure X)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, Nat.succ_add, op.iterate_succ]
      have hstep : op.crossingProbability μ (k + n) ≤
          2 * ((∫ x, f x ∂(op.iterate μ (k + n) : Measure X)) -
            ∫ x, f x ∂(op.uncross (op.iterate μ (k + n)) : Measure X)) :=
        op.potential_drop _ hi hm hc
      linarith only [ih, hstep]
  apply Real.tsum_le_of_sum_range_le (fun k => op.crossing_nonneg μ (k + n))
  intro k
  exact (le_add_of_nonneg_right (mul_nonneg (by norm_num) (integral_nonneg h₀))).trans (h k)

end Operations

namespace Dimension

variable [OrderTop X] (D : Dimension X) (op : Operations X) (μ : ProbabilityMeasure X)

theorem remaining_le_chain (hd : Measurable D.dim) (n : ℕ) {s : Finset X}
    (ho : Ordered (s : Set X)) :
    op.remaining μ n ≤ (2 * (tentSum (D.dim ⊤) : ℝ)) * (op.iterate μ n : Measure X).real (s : Set X)ᶜ := by
  have hm := D.measurable_crossings op hd
  haveI := D.measurable_singletons hm hd
  obtain ⟨f, hf, h₀, hu, hv, hc⟩ := D.chain_potential op hd ho
  have hi : Test f := fun ξ _ => bounded_integrable hf h₀ hu ξ
  let K := (tentSum (D.dim ⊤) : ℝ)
  let η := (op.iterate μ n : Measure X)
  have he : f ≤ (s : Set X)ᶜ.indicator (fun _ => K) := by
    intro x
    by_cases hx : x ∈ (s : Set X)ᶜ
    · rw [Set.indicator_of_mem hx]
      exact hu x
    · rw [Set.indicator_of_notMem hx, hv x (not_not.mp hx)]
  have ht := s.finite_toSet.measurableSet.compl
  have hb := integral_mono (hi η) ((integrable_const K).indicator ht) he
  rw [integral_indicator ht, setIntegral_const, smul_eq_mul] at hb
  apply (op.remaining_le_potential μ hi hm h₀ hc n).trans
  change 2 * (∫ x, f x ∂η) ≤ (2 * (tentSum (D.dim ⊤) : ℝ)) * η.real (s : Set X)ᶜ
  unfold K at hb
  linarith only [hb]

def rateConstant : ℝ := (2 * (tentSum (D.dim ⊤) : ℝ)) ^ 2 * ((D.dim ⊤ - 1 : ℕ) : ℝ)

omit [MeasurableSpace X] in
theorem rateConstant_exact :
    D.rateConstant = 4 * (((D.dim ⊤ ^ 2 / 4 : ℕ) : ℝ)) ^ 2 * ((D.dim ⊤ - 1 : ℕ) : ℝ) := by
  rw [rateConstant, tentSum_exact]
  ring

omit [MeasurableSpace X] in
theorem rateConstant_nonneg : 0 ≤ D.rateConstant := by
  unfold rateConstant
  positivity

theorem remaining_square (hd : Measurable D.dim) (n : ℕ) :
    op.remaining μ n ^ 2 ≤ D.rateConstant * op.crossingProbability μ n := by
  obtain ⟨s, ho, hb⟩ := D.chain_distance (op.iterate μ n) op hd
  have h := pow_le_pow_left₀ (op.remaining_nonneg μ n) (D.remaining_le_chain op μ hd n ho) 2
  rw [mul_pow] at h
  apply h.trans
  apply (mul_le_mul_of_nonneg_left hb (sq_nonneg _)).trans_eq
  exact (mul_assoc _ _ _).symm

end Dimension

/-- Discrete reciprocal decay, including the zero-tail case. The
parameter a can encode an initial bound sharper than C. -/
theorem reciprocal_decay {T : ℕ → ℝ} {C a : ℝ} (ht : ∀ n, 0 ≤ T n)
    (hm : ∀ n, T (n + 1) ≤ T n) (hc : ∀ n, T n ^ 2 ≤ C * (T n - T (n + 1)))
    (h₀ : a * T 0 ≤ C) (n : ℕ) : ((n : ℝ) + a) * T n ≤ C := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rcases (ht n).eq_or_lt with he | hp
    · have hz := le_antisymm ((hm n).trans_eq he.symm) (ht (n + 1))
      rw [hz, mul_zero]
      simpa only [← he, mul_zero] using ih
    · apply le_of_mul_le_mul_left _ hp
      rw [Nat.cast_succ]
      have h₁ := mul_le_mul_of_nonneg_right ih (ht (n + 1))
      have h₂ := mul_le_mul_of_nonneg_left (hm n) (ht n)
      linarith only [h₁, h₂, hc n]

namespace Dimension

variable [OrderTop X] (D : Dimension X) (op : Operations X) (μ : ProbabilityMeasure X)

theorem remaining_decay (hd : Measurable D.dim) {a : ℝ}
    (ha : a * op.remaining μ 0 ≤ D.rateConstant) (n : ℕ) :
    ((n : ℝ) + a) * op.remaining μ n ≤ D.rateConstant := by
  have he := op.remaining_step μ (D.summable_crossing op μ hd)
  apply reciprocal_decay (op.remaining_nonneg μ) _ _ ha n
  · intro k
    linarith only [he k, op.crossing_nonneg μ k]
  · intro k
    rw [he k, add_sub_cancel_right, ← he k]
    exact D.remaining_square op μ hd k

theorem remaining_rate (hd : Measurable D.dim) (n : ℕ) :
    op.remaining μ n ≤ D.rateConstant / ((n : ℝ) + 1) := by
  have h₀ : 1 * op.remaining μ 0 ≤ D.rateConstant := by
    rw [one_mul]
    rcases (op.remaining_nonneg μ 0).eq_or_lt with hz | hp
    · rw [← hz]
      exact D.rateConstant_nonneg
    · apply le_of_mul_le_mul_right _ hp
      rw [← sq]
      apply (D.remaining_square op μ hd 0).trans
      apply mul_le_mul_of_nonneg_left _ D.rateConstant_nonneg
      rw [op.remaining_step μ (D.summable_crossing op μ hd)]
      exact le_add_of_nonneg_right (op.remaining_nonneg μ 1)
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact D.remaining_decay op μ hd h₀ n

end Dimension

namespace ChainLimit

variable [OrderTop X] {op : Operations X} {μ ν : ProbabilityMeasure X} {s : Finset X}
    (h : ChainLimit op μ ν s) (D : Dimension X)

include h

theorem event_rate (hd : Measurable D.dim) (n : ℕ) (U : Set X) :
    |(op.iterate μ n : Measure X).real U - (ν : Measure X).real U| ≤
      D.rateConstant / ((n : ℝ) + 1) :=
  (h.event n U).trans (D.remaining_rate op μ hd n)

theorem integral_rate (hd : Measurable D.dim) (n : ℕ) (f : X → ℝ) (a b : ℝ)
    (hf : Measurable f) (ha : ∀ x, a ≤ f x) (hb : ∀ x, f x ≤ b) :
    |(∫ x, f x ∂(op.iterate μ n : Measure X)) - (∫ x, f x ∂(ν : Measure X))| ≤
      D.rateConstant / ((n : ℝ) + 1) * (b - a) :=
  (h.integral n f a b hf ha hb).trans (mul_le_mul_of_nonneg_right
    (D.remaining_rate op μ hd n) (sub_nonneg.mpr ((ha ⊤).trans (hb ⊤))))

end ChainLimit

end AnalyticSpectrum.Uncross
