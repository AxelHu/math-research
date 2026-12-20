import PlaneGap.Schedule
import PlaneGap.Efron

/-! The conditional law given one letter is the product with this letter fixed. -/

noncomputable section

namespace PlaneGap

open Finset Real

variable {I A : Type*} [DecidableEq I] [Fintype I] [Fintype A] [DecidableEq A]

def coordinate (i : I) (x : I → A) := x i

def replaceAt (i : I) (a : A) (x : I → A) (j : I) :=
  if j = i then a else x j

theorem coordinate_mass (d : I → Law A) (i : I) (a : A) :
    (Law.joint d).mass (Law.event (coordinate i) a) = (d i).p a := by
  let k (j : I) (c : A) := if j = i ∧ c ≠ a then (0 : ℝ) else (d j).p c
  have term (x : I → A) :
      (Law.joint d).weight (Law.event (coordinate i) a) x = ∏ j, k j (x j) := by
    by_cases h : x i = a
    · simp only [Law.weight, Law.event, coordinate, h, decide_true, if_true, Law.joint]
      apply prod_congr rfl
      intro j _
      by_cases hj : j = i
      · simp [k,hj,h]
      · simp [k,hj]
    · have hz : k i (x i) = 0 := by simp [k,h]
      rw [prod_eq_zero (mem_univ i) hz]
      simp [Law.weight, Law.event,coordinate,h]
  unfold Law.mass
  simp_rw [term]
  rw [← Fintype.prod_sum k, prod_eq_single i]
  · have h (c : A) : k i c = if c = a then (d i).p a else 0 := by
      by_cases hc : c = a <;> simp [k,hc]
    simp [h]
  · intro j _ hj
    simp [k,hj,(d j).total]
  · simp

theorem weighted_replace (d : I → Law A) (i : I) (a : A) (f : (I → A) → ℝ) :
    (∑ x, (Law.joint d).weight (Law.event (coordinate i) a) x * f x) =
    (Law.joint d).avg (fun x => f (replaceAt i a x)) * (d i).p a := by
  let P := Law.joint d
  let g (x : I → A) := if x i = a then f x else 0
  have hs := exchange d {i} (fun z => g z.1)
  have hm (x y : I → A) :
      g (mix {i} x y) = if y i = a then f (replaceAt i a x) else 0 := by
    by_cases h : y i = a
    · have hmix : mix {i} x y = replaceAt i a x := by
        funext j
        by_cases hj : j = i <;> simp [mix,replaceAt,hj,h]
      simp [hmix,replaceAt,g,h]
    · simp [g,mix,h]
  simp only [swap, hm, Law.avg_pair, Law.avg_const] at hs
  have he (x : I → A) :
      P.avg (fun y => if y i = a then f (replaceAt i a x) else 0) =
      f (replaceAt i a x) * (d i).p a := by
    rw [← coordinate_mass d i a, mul_comm, Law.mass, sum_mul]
    simp [P,Law.avg,Law.weight,Law.event,coordinate,mul_ite,ite_mul]
  change P.avg (fun x => P.avg (fun y => if y i = a then f (replaceAt i a x) else 0)) =
    P.avg g at hs
  simp_rw [he] at hs
  rw [Law.avg_mul_right] at hs
  rw [hs]
  simp [P,Law.avg,Law.weight,Law.event,coordinate,g,mul_ite,ite_mul]

theorem given_replace (d : I → Law A) (i : I) (a : A) (f : (I → A) → ℝ)
    (h : 0 < (Law.joint d).mass (Law.event (coordinate i) a)) :
    ((Law.joint d).given _ h).avg f =
      (Law.joint d).avg (fun x => f (replaceAt i a x)) := by
  rw [Law.given_avg, weighted_replace, ← coordinate_mass d i a, mul_div_cancel_right₀ _ h.ne']

end PlaneGap
