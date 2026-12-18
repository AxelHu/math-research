import ConditionalPowers.TorusChart
import ConditionalPowers.LatticeFourier
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! The characters of the actual coordinate torus are the Euclidean
waves at the corresponding orthonormal dual-lattice frequencies. -/
noncomputable section
namespace ConditionalPowers.TorusCharacter
open Set Function UnitAddTorus TorusChart GaussianPairs MeasureTheory
open scoped Topology RealInnerProductSpace FourierTransform
variable {W I : Type*} [Fintype I] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W]

def mode (b : OrthonormalBasis I ℝ W) (n : I→ℤ) : W :=
  b.toBasis.equivFun.symm (fun i => (n i:ℝ))

omit [FiniteDimensional ℝ W] in
theorem mode_inner (b : OrthonormalBasis I ℝ W) (n : I→ℤ) (x : W) :
    ⟪mode b n,x⟫ = ∑ i, (n i:ℝ)*b.toBasis.equivFun x i := by
  rw [← b.sum_inner_mul_inner (mode b n) x]
  apply Finset.sum_congr rfl
  intro i hi
  have h₁ : ⟪mode b n,b i⟫ = (n i:ℝ) := by
    rw [real_inner_comm,← b.repr_apply_apply,← b.coe_toBasis_repr_apply,
      ← Module.Basis.equivFun_apply,mode,LinearEquiv.apply_symm_apply]
  rw [h₁,← b.repr_apply_apply,← b.coe_toBasis_repr_apply,
    ← Module.Basis.equivFun_apply]

omit [FiniteDimensional ℝ W] in
theorem mFourier_chart (b : OrthonormalBasis I ℝ W) (n : I→ℤ) (x : W) :
    mFourier (-n) (chart b x) = wave (mode b n) x := by
  simp only [mFourier,ContinuousMap.coe_mk,chart,fourier_coe_apply,Pi.neg_apply,
    Int.cast_neg,Complex.ofReal_one,div_one]
  rw [← Complex.exp_sum,wave,mode_inner]
  apply congrArg Complex.exp
  calc
    _ = ∑ i, ((-2*Real.pi*((n i:ℝ)*b.toBasis.equivFun x i) : ℝ):ℂ)*Complex.I := by
      apply Finset.sum_congr rfl
      intro i hi
      push_cast
      ring
    _ = _ := by
      simp only [← Complex.ofReal_sum,← Finset.sum_mul, ← Finset.mul_sum]

omit [FiniteDimensional ℝ W] in
theorem mode_annihilator (b : OrthonormalBasis I ℝ W) (n : I→ℤ) (z : lattice b) :
    wave (mode b n) (z:W) = 1 := by
  rw [← mFourier_chart]
  have E : chart b (z:W) = chart b 0 := (chart_eq_iff b _ _).mpr (by simpa only [sub_zero] using z.2)
  rw [E,mFourier_chart,wave,inner_zero_right,mul_zero,Complex.ofReal_zero,zero_mul,Complex.exp_zero]

end ConditionalPowers.TorusCharacter
