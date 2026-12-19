import LinearRate.Cuts
import LinearRate.Scalar

/-! The one-step estimate without a loss factor. The two endpoint
events at a cut are combined before the convex supporting line. -/

noncomputable section

namespace LinearRate

open AnalyticSpectrum.Uncross MeasureTheory Finset

variable {X : Type*} [Lattice X] (D : Dimension X)

variable [OrderTop X]

def halfRank : ℝ := (D.dim ⊤ : ℝ) / 2

theorem halfRank_pos (hd : 0 < D.dim ⊤) : 0 < halfRank D :=
  div_pos (Nat.cast_pos.mpr hd) (by norm_num)

variable [MeasurableSpace X] (op : Operations X) (μ : ProbabilityMeasure X)

include op in
theorem potential_half (hd : Measurable D.dim) : potential D μ ≤ halfRank D := by
  unfold halfRank
  linarith only [twice_potential_le D op μ hd]

include op in
theorem tangent_sum (hd : Measurable D.dim) (h : 0 < D.dim ⊤) :
    let a := potential D μ / halfRank D
    (∑ i ∈ cuts D, (bend a + slope a * (cutMass D μ i - a))) =
      2 * (potential D μ - 9 * potential D μ /
        (3 + root (halfRank D) (potential D μ))^2) := by
  intro a
  have hh : (D.dim ⊤ : ℝ) * a = 2 * potential D μ := by
    unfold a halfRank
    have hp : 0 < (D.dim ⊤ : ℝ) := Nat.cast_pos.mpr h
    field_simp
  rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, sum_cuts D op μ hd,
    sum_const, sum_const, card_cuts D, nsmul_eq_mul, nsmul_eq_mul, hh, sub_self, mul_zero,
    add_zero, bend, mul_sub, hh, ← mul_div_assoc]
  rw [show (D.dim ⊤ : ℝ) * (9*a) = 9*((D.dim ⊤ : ℝ)*a) by ring, hh]
  unfold a root
  ring

theorem contraction (hd : Measurable D.dim) (h : 0 < D.dim ⊤) :
    let m := 9 * potential D μ / (3 + root (halfRank D) (potential D μ))^2
    potential D (op.uncross μ) ≤ m ∧ (0 < potential D μ → potential D (op.uncross μ) < m) := by
  let a := potential D μ / halfRank D
  let g := fun i => bend a + slope a * (cutMass D μ i - a)
  let f := fun i => localCost (leftMass D μ i) (rightMass D μ i)
  have ha : 0 ≤ a := div_nonneg (potential_nonneg D μ) (halfRank_pos D h).le
  have hg (i : ℕ) : g i ≤ bend (cutMass D μ i) :=
    bend_support (cut_nonneg D μ i) ha
  have hf (i : ℕ) : g i ≤ f i := (hg i).trans
    (bend_le (left_nonneg D μ i) (right_nonneg D μ i) (cut_le D op μ hd i))
  have he : (∑ i ∈ cuts D, g i) = 2 * (potential D μ - 9 * potential D μ /
      (3 + root (halfRank D) (potential D μ))^2) := tangent_sum D op μ hd h
  have hu : (∑ i ∈ cuts D, f i) ≤ 2 * (potential D μ - potential D (op.uncross μ)) :=
    local_cost_bound D op μ hd
  dsimp only
  constructor
  · have hb := sum_le_sum (s := cuts D) (fun i _ => hf i)
    linarith only [he, hu, hb]
  intro hv
  have hs : 0 < ∑ i ∈ cuts D, cutMass D μ i := by
    rw [sum_cuts D op μ hd]
    exact mul_pos (by norm_num) hv
  have hex : ∃ i ∈ cuts D, 0 < cutMass D μ i := by
    by_contra! hn
    exact hs.not_ge (sum_nonpos hn)
  obtain ⟨i, hi, hp⟩ := hex
  have hh : g i < f i := (hg i).trans_lt
    (bend_strict (left_nonneg D μ i) (right_nonneg D μ i) hp (cut_le D op μ hd i))
  have hb := sum_lt_sum (s := cuts D) (fun j _ => hf j) ⟨i, hi, hh⟩
  linarith only [he, hu, hb]

end LinearRate
