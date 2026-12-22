import EntropySubgroups.Countable.Defs

/-!
# A common lower error for all quotient entropies

The difference between the label charge and the signal charge is
nonnegative at each label. Summing that difference first on the cut and
then on all labels bounds the missing signal charge by the missing label
entropy. The same error applies simultaneously to every quotient.
-/

noncomputable section

open Finset Filter Real
open scoped Topology
open EntropyIncrements.Gauss

namespace EntropySubgroups

variable {α G : Type*} {p : α → ℝ} {s : ℕ → Finset α}

/-- Tail of the label entropy plus the cost of normalization. -/
def truncationLoss (p : α → ℝ) (b : Finset α) : ℝ :=
  (∑' i, p i * (-log (p i))) - (∑ i ∈ b, p i * (-log (p i))) - log (∑ i ∈ b, p i)

theorem truncationLoss_tendsto (hs : HasSum p 1)
    (he : Summable (fun i => p i * (-log (p i)))) :
    Tendsto (truncationLoss p) atTop (𝓝 0) := by
  have hm : Tendsto (fun b : Finset α => ∑ i ∈ b, p i) atTop (𝓝 1) := hs
  have hl : Tendsto (fun b : Finset α => ∑ i ∈ b, p i * (-log (p i))) atTop
      (𝓝 (∑' i, p i * (-log (p i)))) := he.hasSum
  have h := ((tendsto_const_nhds (x := ∑' i, p i * (-log (p i)))).sub hl).sub
    (hm.log one_ne_zero)
  rw [sub_self, log_one, sub_zero] at h
  exact h

/-- A signal-independent lower bound. The cut is only required to have
positive mass, and the outputs need no algebraic structure. -/
theorem cut_entropy_lower (hp : ∀ i, 0 < p i) (hs : HasSum p 1)
    (he : Summable (fun i => p i * (-log (p i)))) (b : Finset α)
    (hb : 0 < ∑ i ∈ b, p i) (Y : α → G) :
    countableEntropy p Y - truncationLoss p b ≤
      discreteEntropy (cutWeight p b) (fun i => Y i.1) := by
  have hout := countableEntropy_summable p Y hp hs he
  have htail := (he.sub hout).sum_le_tsum b (fun i _ => sub_nonneg.mpr
    (mul_le_mul_of_nonneg_left
      (neg_le_neg (log_le_log (hp i) (weight_le_countableAtom p Y hp hs i))) (hp i).le))
  rw [sum_sub_distrib, he.tsum_sub hout] at htail
  have hr : (∑ i ∈ b, p i * (-log (countableAtom p Y i))) ≤ partialEntropy p Y b := by
    refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (neg_le_neg ?_) (hp i).le
    exact log_le_log ((hp i).trans_le (weight_le_partialAtom p Y hp hi))
      (partialAtom_le_countableAtom p Y hp hs b i)
  have hn : 0 ≤ ∑ i ∈ b, p i * (-log (countableAtom p Y i)) :=
    sum_nonneg fun i _ => mul_nonneg (hp i).le (neg_nonneg.mpr
      (log_nonpos (countableAtom_pos p Y hp hs i).le (countableAtom_le_one p Y hp hs i)))
  have hm := sum_le_hasSum b (fun i _ => (hp i).le) hs
  have hu := le_div_self (hn.trans hr) hb hm
  unfold cutWeight countableEntropy truncationLoss
  rw [discreteEntropy_normalize p Y hp b hb]
  linarith only [htail, hr, hu]

variable [AddCommGroup G]

/-- A single exhaustion works for all finite subgroups, including those
chosen after seeing the cut. No nonemptiness is needed at early stages. -/
theorem cut_single_eventually_separated (hp : ∀ i, 0 < p i) (hs : HasSum p 1)
    (he : Summable (fun i => p i * (-log (p i))))
    (hmono : Monotone s) (hcover : ∀ i, ∃ n, i ∈ s n) (Y : α → G)
    {d ε : ℝ} (hAway : Away p Y d) (hε : 0 < ε) :
    ∀ᶠ n in atTop, Separated (cutWeight p (s n)) (fun i => Y i.1) (d - ε) := by
  have hex := tendsto_finset_exhaustion s hmono hcover
  have hm : Tendsto (fun b : Finset α => ∑ i ∈ b, p i) atTop (𝓝 1) := hs
  have hl := (truncationLoss_tendsto hs he).comp hex
  have hY := discreteEntropy_tendsto_countableEntropy p Y hp hs he s hmono hcover
  have herr := hl.add ((hY.sub (tendsto_const_nhds (x := countableEntropy p Y))).div_const 2)
  rw [sub_self, zero_div, add_zero] at herr
  filter_upwards [(hm.comp hex).eventually (Ioi_mem_nhds zero_lt_one),
    herr.eventually (Iio_mem_nhds hε)] with n hn hsmall
  change truncationLoss p (s n) +
    (discreteEntropy (cutWeight p (s n)) (fun i => Y i.1) - countableEntropy p Y) / 2 < ε
    at hsmall
  intro V hV
  have hd := hAway V hV
  have hq := cut_entropy_lower hp hs he (s n) hn (fun i => QuotientAddGroup.mk' V (Y i))
  unfold countableGap at hd
  unfold subgroupGap
  linarith only [hd, hq, hsmall]

end EntropySubgroups
