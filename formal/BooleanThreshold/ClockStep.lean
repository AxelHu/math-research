import BooleanThreshold.Reflection

/-! The sharp correction to the common multiplier. At large reference
values, traces with at least half the coordinates pay for the possible
negative diagonal coefficient. -/

noncomputable section
namespace BooleanThreshold

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {μ ν : Weights ι} {p q t : ℝ} {A : Finset ι}

def SlowVariation (ν : Weights ι) (q t : ℝ) : Prop :=
  ∀ A, A.Nonempty → 1/2 < t * excess ν q A →
    ∀ B ⊆ A, B.Nonempty → A.card ≤ 2 * B.card →
      excess ν q A - excess ν q B ≤ t^2

def nextMultiplier (t : ℝ) : ℝ := t - t^2 + t^4

theorem Reference.trace_bound (hμ : Marginals μ p) (hν : Reference ν q)
    (ht : 0 ≤ t) (hd : Dominated μ p ν q t) (hv : SlowVariation ν q t)
    (ha : A.Nonempty) (hs : 1/2 < t * excess ν q A) (X : Finset ι) :
    weightedRow μ ν t A X * discrepancy μ ν p q t (A ∩ X) ≤
      t * (ν X * large A X) * min 0 (discrepancy μ ν p q t A + t^3) := by
  by_cases hbig : A.card ≤ 2 * (A ∩ X).card
  · rw [large, if_pos hbig]
    by_cases he : A ∩ X = ∅
    · simp [active, weightedRow, he]
    have hb := nonempty_iff_ne_empty.mpr he
    have hg := mul_le_mul_of_nonneg_left
      (hv A ha hs (A ∩ X) inter_subset_left hb hbig) ht
    have hm := excess_mono hμ.nonneg p
      (show A ∩ X ⊆ A from inter_subset_left)
    have h0 : discrepancy μ ν p q t (A ∩ X) ≤ 0 := sub_nonpos.mpr (hd _ hb)
    have hu : discrepancy μ ν p q t (A ∩ X) ≤
        min 0 (discrepancy μ ν p q t A + t^3) := by
      apply le_min h0
      unfold discrepancy
      linarith only [hm, hg]
    have hr : t * (ν X * active A X) ≤ weightedRow μ ν t A X := by
      unfold weightedRow
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (hμ.nonneg X))
        (active_bounds A X).1
    exact (mul_le_mul_of_nonpos_right hr h0).trans
      (mul_le_mul_of_nonneg_left hu
        (mul_nonneg ht (mul_nonneg (hν.nonneg X) (active_bounds A X).1)))
  · rw [large, if_neg hbig, mul_zero, mul_zero, zero_mul]
    exact row_nonpos hμ.nonneg hν.nonneg ht (fun B _ hB => hd B hB) X

theorem Reference.large_bound (hμ : Marginals μ p) (hν : Reference ν q)
    (hsym : mirror ν = ν) (ht : 0 ≤ t) (hd : Dominated μ p ν q t)
    (hv : SlowVariation ν q t) (ha : A.Nonempty) (hs : 1/2 < t * excess ν q A) :
    (∑ X, weightedRow μ ν t A X * discrepancy μ ν p q t (A ∩ X)) ≤
      t * excess ν q A * (discrepancy μ ν p q t A + t^3) := by
  apply (Finset.sum_le_sum
    (s := univ) (fun X _ => hν.trace_bound hμ ht hd hv ha hs X)).trans
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  apply (mul_le_mul_of_nonpos_right
    (mul_le_mul_of_nonneg_left (hν.large_mass hsym ha) ht) (min_le_left _ _)).trans
  exact mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith)

theorem clock_scalar {x y m s t : ℝ}
    (ht : 0 ≤ t) (hs : 0 ≤ s) (hm : m ≤ 1) (hx : x ≤ s) (hu : s ≤ 1)
    (h : 2 * (y - (1-t)*s) ≤ (2-m-2*s)*(x-s) + s*(x-s+t^3)) :
    y ≤ (1-t)*s + t^3*s := by
  have hneg := mul_nonpos_of_nonneg_of_nonpos
    (show 0 ≤ 2-m-s by linarith) (sub_nonpos.mpr hx)
  have hp : 0 ≤ t^3*s := mul_nonneg (pow_nonneg ht _) hs
  linarith only [h, hneg, hp]

theorem Reference.clock_step (hμ : Marginals μ p) (hν : Reference ν q)
    (hsym : mirror ν = ν) (ht : 0 < t) (htp : t ≤ p) (hp : p < 1)
    (hd : Dominated μ p ν q t) (hv : SlowVariation ν q t) :
    Dominated (update μ) p ν q (nextMultiplier t) := by
  intro A ha
  have hactive : 0 ≤ t * excess ν q A := (hμ.nonnegative ha).trans (hd A ha)
  have hpos := nonneg_of_mul_nonneg_right hactive ht
  rcases le_or_gt (1-p) (nextMultiplier t * excess ν q A) with hdone|hnext
  · exact (hμ.update.ceiling A).trans hdone
  have hu : t * excess ν q A ≤ 1 := by
    have hc : t*(1-p) ≤ nextMultiplier t := by
      unfold nextMultiplier
      nlinarith only [mul_le_mul_of_nonneg_left htp ht.le, sq_nonneg (t^2)]
    have e := mul_le_mul_of_nonneg_right hc hpos
    apply le_of_mul_le_mul_right _ (sub_pos.mpr hp)
    linarith only [e, hnext]
  have hm := hμ.toProbability.partial_le_one A
  have hx := hd A ha
  have heq : nextMultiplier t * excess ν q A =
      (1-t)*(t*excess ν q A) + t^3*(t*excess ν q A) := by
    unfold nextMultiplier
    ring
  rw [heq]
  rcases le_or_gt (t * excess ν q A) (1/2) with hsmall|hlarge
  · have hneg := mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ 2 - partialMass μ A - 2*(t * excess ν q A) by linarith)
      (sub_nonpos.mpr hx)
    have hgain : 0 ≤ t^3*(t*excess ν q A) := mul_nonneg (pow_nonneg ht.le _) hactive
    linarith only [hν.one_step hμ ht.le hd ha, hneg, hgain]
  · apply clock_scalar ht.le hactive hm hx hu
    have e := polarization μ ν p q t A
    rw [hν.mass A ha, hν.balance A ha] at e
    have hbound := hν.large_bound hμ hsym ht.le hd hv ha hlarge
    unfold discrepancy at e hbound
    rw [hμ.toProbability.next_excess]
    linarith only [e, hbound]

end BooleanThreshold
