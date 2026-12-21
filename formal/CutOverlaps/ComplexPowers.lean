import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-! Every complex power of order at least two has collisions
in every neighbourhood of the origin. An analytic change of
coordinate with nonzero derivative preserves this obstruction. -/

noncomputable section
open Set Filter Topology
namespace CutOverlaps.Univalent

variable {n : ℕ} {x : ℂ} {f h : ℂ → ℂ} {W U : Set ℂ}

theorem collision (large : 1 < n) (near : W ∈ 𝓝 0) :
    ∃ u ∈ W, ∃ v ∈ W, u ≠ v ∧ u^n = v^n := by
  let ζ := Complex.exp (2 * Real.pi * Complex.I / n)
  have root : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n (by omega)
  have turn : Tendsto (fun z : ℂ => ζ*z) (𝓝 0) (𝓝 0) := by
    have c : Continuous (fun z : ℂ => ζ*z) := continuous_const.mul continuous_id
    simpa only [mul_zero] using c.tendsto (0:ℂ)
  have event : ∀ᶠ z in 𝓝 0, z ∈ W := near
  have spun : ∀ᶠ z in 𝓝 0, ζ*z ∈ W := turn near
  have raw : ∀ᶠ z : ℂ in 𝓝[≠] 0, z ∈ W ∧ ζ*z ∈ W :=
    (event.and spun).filter_mono nhdsWithin_le_nhds
  obtain ⟨u,⟨hu,hv⟩,ne⟩ := (raw.and self_mem_nhdsWithin).exists
  have nz : u ≠ 0 := ne
  refine ⟨u,hu,ζ*u,hv,?_,?_⟩
  · intro eq
    exact root.ne_one large (mul_right_cancel₀ nz (eq.symm.trans (one_mul _).symm))
  rw [mul_pow,root.pow_eq_one,one_mul]

theorem order_one (inj : InjOn f U) (near : U ∈ 𝓝 x)
    (dh : HasStrictDerivAt h 1 x) (zero : h x = 0) {c : ℂ}
    (eq : ∀ᶠ z in 𝓝 x, f z - f x = c * h z^n) (pos : 0 < n) : n = 1 := by
  by_contra ne
  let V := {z ∈ U | f z - f x = c * h z^n}
  have inside : V ∈ 𝓝 x := inter_mem near eq
  have image : h '' V ∈ 𝓝 0 := by
    rw [←zero,←dh.map_nhds_eq one_ne_zero]
    exact image_mem_map inside
  obtain ⟨u,⟨a,ha,rfl⟩,v,⟨b,hb,rfl⟩,distinct,same⟩ := collision (by omega : 1 < n) image
  have equal : f a - f x = f b - f x := ha.2.trans ((congrArg (c * ·) same).trans hb.2.symm)
  exact distinct (congrArg h (inj ha.1 hb.1 (sub_left_inj.mp equal)))

end CutOverlaps.Univalent
