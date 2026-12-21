import CircleLists.Ordered.SmallSolve

/-! Group arbitrary rectangular rows by output box, then pay for overlapping outputs and localized errors separately. -/

noncomputable section
open Finset
open scoped Classical ComplexConjugate ComplexOrder MatrixOrder

namespace CircleLists.Ordered

open scoped InnerProductSpace
open ContinuousLinearMap

namespace Hilbert

variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {K : I → Type*} [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace ℂ (K i)]
variable [∀ i, CompleteSpace (K i)]
variable (P : (i : I) → H →L[ℂ] K i) (s : Finset I)
variable {J : Type*} [DecidableEq J] (a : I → J) (t : Finset J)

def grouped (x : H) (j : J) :=
  Real.sqrt (mass P (s.filter fun i => a i = j) x)

omit [CompleteSpace H] [∀ i, CompleteSpace (K i)] in
theorem grouped_sq (ha : ∀ i ∈ s, a i ∈ t) (x : H) :
    ∑ j ∈ t, (grouped P s a x j)^2 = mass P s x := by
  simp_rw [grouped,Real.sq_sqrt (mass_nn _ _ _)]
  unfold mass
  exact sum_fiberwise_of_maps_to (f:=fun i => ‖P i x‖^2) ha

omit [DecidableEq J] in
theorem pair_sum (p q : J → ℝ) {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hp : ∑ j ∈ t, (p j)^2 ≤ A^2) (hq : ∑ j ∈ t, (q j)^2 ≤ B^2) :
    ∑ j ∈ t, p j * q j ≤ A * B := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  exact (sum_mul_sq_le_sq_mul_sq t p q).trans
    (mul_le_mul hp hq (sum_nonneg (fun j _ => sq_nonneg _)) (sq_nonneg _))

omit [CompleteSpace H] [∀ i, CompleteSpace (K i)] in
theorem group_pair (ha : ∀ i ∈ s, a i ∈ t) (x : H) (q : J → ℝ) {R : ℝ} (hr : 0 ≤ R)
    (hq : ∑ j ∈ t, (q j)^2 ≤ (R*‖x‖)^2) :
    ∑ j ∈ t, grouped P s a x j * q j ≤ R/2 * cost P s x := by
  have hn := mass_nn P s x
  have hs := pair_sum t (grouped P s a x) q (Real.sqrt_nonneg (mass P s x))
    (show 0 ≤ R*‖x‖ by positivity) (by rw [grouped_sq _ _ _ _ ha,Real.sq_sqrt hn]) hq
  apply hs.trans
  have hy : Real.sqrt (mass P s x) * ‖x‖ ≤ cost P s x/2 := by
    unfold cost
    nlinarith only [Real.sq_sqrt hn,sq_nonneg (Real.sqrt (mass P s x) - ‖x‖)]
  linarith only [mul_le_mul_of_nonneg_left hy hr]

end Hilbert

end CircleLists.Ordered
