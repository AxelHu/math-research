import DistinctPressure.DirectFraction
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section

open Set Polynomial Filter
open scoped Topology

namespace DistinctPressure

variable {K : Set ℝ} {g : ℝ → ℝ} {P Q : ℝ[X]} {n : ℕ}

/-- A genuine projective transformation with no pole on the base set. -/
def ProjectiveOn (K : Set ℝ) (g : ℝ → ℝ) : Prop :=
  ∃ a b c d : ℝ, a * d - b * c ≠ 0 ∧
    ∀ x ∈ K, c * x + d ≠ 0 ∧ g x = (a * x + b) / (c * x + d)

private theorem equal_derivatives {f h : ℝ → ℝ} {x a b : ℝ}
    (hu : UniqueDiffOn ℝ K) (hx : x ∈ K) (he : ∀ y ∈ K, f y = h y)
    (hf : HasDerivAt f a x) (hh : HasDerivAt h b x) : a = b := by
  have hd : HasDerivWithinAt f b K x := hh.hasDerivWithinAt.congr_of_mem he hx
  exact (hf.hasDerivWithinAt.derivWithin (hu x hx)).symm.trans (hd.derivWithin (hu x hx))

private theorem linear_deriv (a b x : ℝ) :
    HasDerivAt (fun t => a * t + b) a x := by
  simpa using ((hasDerivAt_id' x).const_mul a).add_const b

theorem projective_of_linear_fraction {a b c d : ℝ}
    (hu : UniqueDiffOn ℝ K) {x : ℝ} (hx : x ∈ K) (hn : deriv g x ≠ 0)
    (he : ∀ y ∈ K, c * y + d ≠ 0 ∧ g y = (a * y + b) / (c * y + d)) :
    ProjectiveOn K g := by
  refine ⟨a, b, c, d, ?_, he⟩
  have hf : ∀ y ∈ K, (g * (fun t => c * t + d)) y = a * y + b :=
    fun y hy => (eq_div_iff (he y hy).1).mp (he y hy).2
  have hd := equal_derivatives hu hx hf
    ((differentiableAt_of_deriv_ne_zero hn).hasDerivAt.mul (linear_deriv c d x))
    (linear_deriv a b x)
  have hid : a * d - b * c = deriv g x * (c * x + d) ^ 2 := by
    have hg : g x * (c * x + d) = a * x + b := hf x hx
    calc
      _ = a * (c * x + d) - (a * x + b) * c := by ring
      _ = _ := by rw [← hg, ← hd]; ring
  rw [hid]
  exact mul_ne_zero hn (pow_ne_zero _ (he x hx).1)

/-- Differentiating Q = P g^n and using P g' = 1 gives
(P Q' - P' Q) g = n Q, including at zeros of g. -/
theorem projective_wronskian (hu : UniqueDiffOn ℝ K) (hn : 0 < n)
    (hp : ∀ x ∈ K, P.eval x * deriv g x = 1)
    (hq : ∀ x ∈ K, Q.eval x = P.eval x * g x ^ n) (x : ℝ) (hx : x ∈ K) :
    (P * Q.derivative - P.derivative * Q).eval x * g x = (n : ℝ) * Q.eval x := by
  have dg := (differentiableAt_of_deriv_ne_zero
    (right_ne_zero_of_mul_eq_one (hp x hx))).hasDerivAt
  have hd := equal_derivatives hu hx (f := fun t => Q.eval t)
    (h := (fun t => P.eval t) * g ^ n) hq (Q.hasDerivAt x)
    ((P.hasDerivAt x).mul (dg.pow n))
  simp only [eval_sub, eval_mul, hd, Pi.pow_apply, hq x hx]
  calc
    _ = n * P.eval x * (g x ^ (n-1) * g x) * (P.eval x * deriv g x) := by ring
    _ = _ := by rw [pow_sub_one_mul hn.ne', hp x hx]; ring

private theorem affine_of_constant_pullback (hc : Convex ℝ K) (hu : UniqueDiffOn ℝ K)
    (hne : K.Nonempty) (dp : P.natDegree ≤ 0)
    (hp : ∀ x ∈ K, P.eval x * deriv g x = 1) : ProjectiveOn K g := by
  obtain ⟨x, hx⟩ := hne
  let a := deriv g x
  let b := g x - a * x
  have hlin (y : ℝ) (hy : y ∈ K) : HasDerivAt g a y := by
    have hP : P.eval x = P.eval y := by rw [eq_C_of_natDegree_le_zero dp]; simp
    have he : deriv g y = a := mul_left_cancel₀ (left_ne_zero_of_mul_eq_one (hp y hy))
      (by rw [hp y hy, ← hP]; exact (hp x hx).symm)
    rw [← he]
    exact (differentiableAt_of_deriv_ne_zero (right_ne_zero_of_mul_eq_one (hp y hy))).hasDerivAt
  have he : EqOn g (fun y => a * y + b) K := by
    apply hc.eqOn_of_fderivWithin_eq (fun y hy => (hlin y hy).differentiableAt.differentiableWithinAt)
      (fun y _ => (linear_deriv a b y).differentiableAt.differentiableWithinAt) hu _ hx
    · simp [b]
    · intro y hy
      rw [(hlin y hy).hasFDerivAt.hasFDerivWithinAt.fderivWithin (hu y hy),
        (linear_deriv a b y).hasFDerivAt.hasFDerivWithinAt.fderivWithin (hu y hy)]
  refine ⟨a, b, 0, 1, by simpa [a] using right_ne_zero_of_mul_eq_one (hp x hx), ?_⟩
  intro y hy
  simpa using he hy

/-- Only the pullbacks of the constant and the highest monomial are needed.
The base may be a closed nondegenerate interval. -/
theorem projective_of_two_monomials (hK : K.Infinite)
    (hc : Convex ℝ K) (hu : UniqueDiffOn ℝ K)
    (dp : P.natDegree ≤ n) (dq : Q.natDegree ≤ n)
    (hp : ∀ x ∈ K, P.eval x * deriv g x = 1)
    (hq : ∀ x ∈ K, Q.eval x = P.eval x * g x ^ n) :
    ProjectiveOn K g := by
  by_cases hn : 0 < n
  · obtain ⟨x, hx⟩ := hK.nonempty
    have hp' (y : ℝ) (hy : y ∈ K) : P.eval y ≠ 0 := left_ne_zero_of_mul_eq_one (hp y hy)
    have hg : deriv g x ≠ 0 := right_ne_zero_of_mul_eq_one (hp x hx)
    have hq' : Q ≠ 0 := by
      intro hz
      apply hg
      have he (y : ℝ) (hy : y ∈ K) : g y = 0 := by
        apply eq_zero_of_pow_eq_zero (n := n)
        apply Or.resolve_left _ (hp' y hy)
        apply mul_eq_zero.mp
        rw [← hq y hy, hz, eval_zero]
      exact equal_derivatives hu hx he (differentiableAt_of_deriv_ne_zero hg).hasDerivAt
        (hasDerivAt_const x (0 : ℝ))
    obtain ⟨a, b, c, d, h⟩ := polynomial_fraction_of_power hK hn dp dq hp' hq' hq
      (projective_wronskian hu hn hp hq)
    exact projective_of_linear_fraction hu hx hg h
  · exact affine_of_constant_pullback hc hu hK.nonempty (dp.trans (le_of_not_gt hn)) hp

end DistinctPressure
