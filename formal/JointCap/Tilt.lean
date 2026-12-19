import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith

/-! A negative conditional mean gives a common interval of
positive exponents. Only a finite sum is differentiated. -/

noncomputable section

open Real Filter Topology

namespace JointCap

theorem tilt {I : Type*} [Fintype I] {p X : I → ℝ}
    (hp : ∑ i, p i = 1) (hx : ∑ i, p i * X i < 0) :
    ∀ᶠ a : ℝ in 𝓝[>] 0, ∑ i, p i * exp (a * X i) < 1 := by
  let F := fun a : ℝ => ∑ i, p i * exp (a * X i)
  have hd : HasDerivAt F (∑ i, p i * X i) 0 := by
    apply HasDerivAt.fun_sum
    intro i _
    simpa using (((hasDerivAt_id' (0 : ℝ)).mul_const (X i)).exp.const_mul (p i))
  have he : F 0 = 1 := by simpa [F] using hp
  have h := hd.tendsto_slope_zero_right.eventually (gt_mem_nhds hx)
  filter_upwards [h, self_mem_nhdsWithin] with a hq ha
  change 0 < a at ha
  change a⁻¹ • (F (0+a) - F 0) < 0 at hq
  rw [smul_eq_mul, zero_add, he] at hq
  change F a < 1
  by_contra! h'
  exact hq.not_ge (mul_nonneg (inv_nonneg.mpr ha.le) (sub_nonneg.mpr h'))

end JointCap
