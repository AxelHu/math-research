import SpreadProjections.LogGap
import SpreadProjections.Reverse

/-! Sharp finite Pinsker on every union of children, with the manuscript thresholds. -/

noncomputable section
open Finset
open scoped Classical

namespace SpreadProjections

open Real

namespace Law

variable {Ω H K : Type*} [Fintype Ω] (ν μ : Law Ω)

theorem pinsker (hac : ν.Dominated μ) (A : Ω → Prop) :
    2 * (ν.mass A - μ.mass A)^2 ≤ ν.kl μ := by
  let r := ν.mass A - μ.mass A
  have hp (x : Ω) :
      (ν.w x - μ.w x) + 2*r*(2*((if A x then ν.w x else 0) -
        (if A x then μ.w x else 0)) - (ν.w x - μ.w x)) -
        (2/3)*r^2*(ν.w x + 2*μ.w x) ≤ ν.w x * log (ν.w x / μ.w x) := by
    by_cases h : A x
    · rw [if_pos h, if_pos h]
      linarith only [Pinsker.tangent_square (ν.nonneg x) (μ.nonneg x) (hac x) r]
    · rw [if_neg h, if_neg h]
      linarith only [Pinsker.tangent_square (ν.nonneg x) (μ.nonneg x) (hac x) (-r)]
  have ht := sum_le_sum (s := univ) fun x _ => hp x
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, ν.total, μ.total] at ht
  unfold r mass at ht
  unfold mass kl ev
  linarith only [ht]

theorem read_mass [Fintype H] (f : Ω → H) (A : H → Prop) :
    (ν.read f).mass A = ν.mass (fun x => A (f x)) := by
  rw [← ev_indicator, ← ev_indicator]
  exact (ν.ev_by_label f (fun h => mark (A h))).symm

theorem child_pinsker [Fintype K] (hac : ν.Dominated μ)
    (f : Ω → H) (g : Ω → K) {x : Ω} (hx : 0 < ν.w x) (A : K → Prop) :
    2 * ((ν.fibre f (f x)).mass (fun y => A (g y)) -
      (μ.fibre f (f x)).mass (fun y => A (g y)))^2 ≤ ν.localCost μ f g x := by
  rw [← read_mass _ g A, ← read_mass (μ.fibre f (f x)) g A]
  exact pinsker _ _ (read_dom _ _ (ν.fibre_dom μ hac f hx) g) A

/-- Each possible witness may depend on the path. Once the current fibre is
fixed, the test is a union of children. -/
theorem child_test [Fintype K] (hac : ν.Dominated μ) (f : Ω → H) (g : Ω → K)
    {x : Ω} (hx : 0 < ν.w x) (A : K → Prop)
    (hm : 1/4 ≤ (μ.fibre f (f x)).mass (fun y => A (g y)))
    (hc : ν.localCost μ f g x ≤ 1/128) :
    3/16 ≤ (ν.fibre f (f x)).mass (fun y => A (g y)) := by
  have hp := (ν.child_pinsker μ hac f g hx A).trans hc
  by_contra! he
  have hh : (ν.fibre f (f x)).mass (fun y => A (g y)) -
      (μ.fibre f (f x)).mass (fun y => A (g y)) < -(1/16) := by linarith
  nlinarith

end Law

end SpreadProjections
