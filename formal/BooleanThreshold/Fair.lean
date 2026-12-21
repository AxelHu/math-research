import BooleanThreshold.Polarization

/-! The finite reference is specified by its proper trace masses and
disjointness identities. These are the finite inputs from the mixing law.
Their total on the full cube need not be at most one. -/

noncomputable section
namespace BooleanThreshold

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

structure Reference (ν : Weights ι) (q : ℝ) : Prop where
  nonneg : ∀ X, 0 ≤ ν X
  base : ∀ i, excess ν q {i} = 0
  floor : ∀ A, A.Nonempty → (∃ i, A = {i}) ∨ 1 ≤ excess ν q A
  mass : ∀ A, A.Nonempty → partialMass ν A = 2 * excess ν q A
  balance : ∀ A, A.Nonempty → loss ν ν A = 2 * excess ν q A

def Dominated (μ : Weights ι) (p : ℝ) (ν : Weights ι) (q t : ℝ) : Prop :=
  ∀ A, A.Nonempty → excess μ p A ≤ t * excess ν q A

variable {μ ν : Weights ι} {p q t : ℝ} {A : Finset ι}

theorem Marginals.ceiling (hμ : Marginals μ p) (A : Finset ι) :
    excess μ p A ≤ 1 - p :=
  sub_le_sub (hit_le_one hμ.toProbability A) le_rfl

theorem Reference.one_step (hμ : Marginals μ p) (hν : Reference ν q) (ht : 0 ≤ t)
    (h : Dominated μ p ν q t) (ha : A.Nonempty) :
    2 * (excess (update μ) p A - (1-t) * (t * excess ν q A)) ≤
      (2 - partialMass μ A - 2 * (t * excess ν q A)) *
        (excess μ p A - t * excess ν q A) := by
  have hu := upper_by_top hμ.nonneg hν.nonneg ht
    (show ∀ B ⊆ A, B.Nonempty → excess μ p B ≤ t * excess ν q B from
      fun B _ hB => h B hB)
  rw [hν.mass A ha, hν.balance A ha, discrepancy] at hu
  rw [hμ.toProbability.next_excess]
  linarith only [hu]

/-- The negative diagonal coefficient has an explicit quadratic cost.
The slack from the reciprocal clock dominates it. -/
theorem fair_scalar {x y m d s t : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 1/2) (hd : d ≤ 1/2)
    (hx0 : 0 ≤ x) (hx : x ≤ d) (hy : y ≤ d) (hs : x ≤ s)
    (hm : m ≤ 1 - (d-x))
    (hu : 2 * (y - (1-t)*s) ≤ (2 - m - 2*s) * (x-s)) :
    y ≤ s/(1+t) := by
  have hp : 0 < 1+t := by linarith
  have hslack : s/(1+t) - (1-t)*s = s*t^2/(1+t) := by
    field_simp
    ring
  by_cases hdone : d ≤ s/(1+t)
  · exact hy.trans hdone
  have hactive := (div_lt_iff₀ hp).mp (lt_of_not_ge hdone)
  have hpos := hx0.trans hs
  rcases le_or_gt s (1/2) with hsmall|hlarge
  · have hneg := mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ 2-m-2*s by linarith) (sub_nonpos.mpr hs)
    have hmargin : 0 ≤ s*t^2/(1+t) := by positivity
    linarith only [hu, hneg, hmargin, hslack]
  have he : s-d ≤ t/2 := by nlinarith [mul_le_mul_of_nonneg_right hd ht]
  have hc := mul_le_mul_of_nonpos_right
    (show -2*(s-d)+(d-x) ≤ 2-m-2*s by linarith) (sub_nonpos.mpr hs)
  have hsq : (s-d)^2 ≤ (t/2)^2 := by
    exact pow_le_pow_left₀ (by linarith) he 2
  have hcost : 2 * (y - (1-t)*s) ≤ 9*t^2/16 := by
    nlinarith only [hu, hc, hsq, sq_nonneg ((s-d)/2-(d-x))]
  have hmargin : t^2/3 ≤ s*t^2/(1+t) := by
    apply (le_div_iff₀ hp).mpr
    have hm' : (1+t)/3 ≤ s := by linarith
    nlinarith only [mul_le_mul_of_nonneg_right hm' (sq_nonneg t)]
  linarith only [hcost, hmargin, hslack, sq_nonneg t]

theorem Reference.fair_step (hμ : Marginals μ p) (hp : 1/2 ≤ p)
    (hν : Reference ν q) (ht : 0 ≤ t) (ht' : t ≤ 1/2)
    (h : Dominated μ p ν q t) : Dominated (update μ) p ν q (t/(1+t)) := by
  intro A ha
  rw [div_mul_eq_mul_div]
  apply fair_scalar ht ht' (show 1-p ≤ 1/2 by linarith)
    (hμ.nonnegative ha) (hμ.ceiling A) (hμ.update.ceiling A) (h A ha)
    _ (hν.one_step hμ ht h ha)
  unfold excess
  linarith only [partial_le_hit hμ.nonneg A]

theorem Reference.fair (hμ : Marginals μ p) (hp : 1/2 ≤ p)
    (hν : Reference ν q) (n : ℕ) :
    Dominated (orbit μ n) p ν q (1/((n:ℝ)+2)) := by
  induction n with
  | zero =>
    intro A ha
    rw [orbit]
    rcases hν.floor A ha with h|h
    · obtain ⟨i, rfl⟩ := h
      rw [hν.base, hμ.zero_singleton, mul_zero]
    · norm_num
      linarith only [h, hp, hμ.ceiling A]
  | succ n ih =>
    have hstep := hν.fair_step (hμ.iterate n) hp (by positivity)
      (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith [Nat.cast_nonneg (α := ℝ) n]) ih
    rw [orbit, Nat.cast_succ]
    convert hstep using 1
    field_simp
    ring

end BooleanThreshold
