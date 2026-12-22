import EntropySubgroups.Loss.Moments
import EntropySubgroups.Residue.Basic

/-!
# Lifting a test from one cyclic quotient

The comparison law for a row has the residue distribution of the input,
but uses the conditional probabilities of a shifted reference Gaussian.
-/

noncomputable section

open Real Finset
namespace EntropySubgroups.Loss
open Theta Residue Section

variable (p : ℕ) [NeZero p] {s r : ℝ}

theorem test_sum (hs : 0 < s) (F : ZMod p → ℝ) :
    HasSum (fun z : ℤ => law s z * F z) (∑ a, mass p s a * F a) := by
  have ha (a : ZMod p) (_ : a ∈ univ) :
      HasSum (fun z : ℤ => (if (z : ZMod p) = a then law s z else 0) * F a)
        (mass p s a * F a) :=
    (mass_summable p hs a).hasSum.mul_right (F a)
  simpa only [ite_mul, zero_mul, sum_ite_eq, mem_univ, if_true] using hasSum_sum ha

theorem residue_le (hs : 0 < s) : h p s ≤ cost s s := by
  refine hasSum_le (fun z => ?_) (test_sum p hs (fun a => -log (mass p s a))) (own_cost hs)
  have hu : law s z ≤ mass p s z := by
    have hc := (mass_summable p hs z).le_tsum z (fun x _ => by
      split <;> simp [(law_pos hs x).le])
    simpa only [if_true, mass] using hc
  exact mul_le_mul_of_nonneg_left (neg_le_neg (log_le_log (law_pos hs _) hu)) (law_pos hs _).le

def rowLaw (s r : ℝ) (x y : ℤ) :=
  law r (x+y) * (mass p s y / mass p r (x+y : ZMod p))

theorem rowLaw_pos (hs : 0 < s) (hr : 0 < r) (x y : ℤ) :
    0 < rowLaw p s r x y :=
  mul_pos (law_pos hr _) (div_pos (mass_pos p hs _) (mass_pos p hr _))

theorem rowLaw_sum (hs : 0 < s) (hr : 0 < r) (x : ℤ) :
    HasSum (rowLaw p s r x) 1 := by
  let F := fun a : ZMod p => mass p s (a - x) / mass p r a
  have he : ∑ a, mass p r a * F a = 1 := by
    have hre (a : ZMod p) : mass p r a * F a = mass p s (a - x) :=
      mul_div_cancel₀ _ (mass_pos p hr a).ne'
    simp_rw [hre]
    exact ((Equiv.subRight (x : ZMod p)).sum_comp (mass p s)).trans (mass_isLaw p hs).2
  have h := (Equiv.addLeft x).hasSum_iff.mpr (test_sum p hr F)
  rw [he] at h
  simpa only [rowLaw, Function.comp_def, Equiv.coe_addLeft, F, Int.cast_add,
    add_sub_cancel_left] using h

def cross (s r : ℝ) (a : ZMod p) :=
  ∑ b, mass p s b * (-log (mass p r (a+b)))

def rowLoss (s r : ℝ) (x : ℤ) :=
  cost s r + (x:ℝ)^2 / (2*r^2) - cost s s + h p s - cross p s r x

theorem rowLoss_nonneg (hs : 0 < s) (hr : 0 < r) (x : ℤ) :
    0 ≤ rowLoss p s r x := by
  have ha := ((shifted_cost hs hr x).sub (own_cost hs)).add
    (test_sum p hs (fun a => -log (mass p s a)))
  have hb := ha.sub (test_sum p hs (fun a => -log (mass p r (x+a : ZMod p))))
  have hm := hasSum_le (a₁ := 1-1) (fun y => ?_)
    ((law_hasSum hs).sub (rowLaw_sum p hs hr x)) hb
  · rw [sub_self] at hm
    exact hm
  have hg := gibbs_term (law_pos hs y) (rowLaw_pos p hs hr x y)
  rw [rowLaw, log_mul (law_pos hr _).ne'
    (div_pos (mass_pos p hs _) (mass_pos p hr _)).ne',
    log_div (mass_pos p hs _).ne' (mass_pos p hr _).ne'] at hg
  unfold rowLaw
  linarith only [hg]

end EntropySubgroups.Loss
