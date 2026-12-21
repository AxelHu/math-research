import CircleLists.Ordered.RateTrace
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! Real differentiation of composition and adjoints of complex-linear operators in operator norm. -/

noncomputable section
open Finset
open scoped Classical ComplexConjugate ComplexOrder MatrixOrder

namespace CircleLists.Ordered

open scoped InnerProductSpace
open ContinuousLinearMap

namespace Hilbert

variable {U V X : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
variable [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable [NormedAddCommGroup X] [InnerProductSpace ℂ X]

theorem comp_diff {a : ℝ → V →L[ℂ] X} {b : ℝ → U →L[ℂ] V}
    {a' : V →L[ℂ] X} {b' : U →L[ℂ] V} {t : ℝ}
    (ha : HasDerivAt a a' t) (hb : HasDerivAt b b' t) :
    HasDerivAt (fun r => (a r).comp (b r)) (a'.comp (b t) + (a t).comp b') t := by
  let k := fun p : (V →L[ℂ] X) × (U →L[ℂ] V) => p.1.comp p.2
  have hk : IsBoundedBilinearMap ℝ k := by
    constructor
    · intro f g h
      rfl
    · intro c f g
      rfl
    · intro f g h
      ext v
      exact map_add f _ _
    · intro c f g
      ext v
      change f (c • g v) = c • f (g v)
      rw [←Complex.coe_smul,←Complex.coe_smul,map_smul]
    · exact ⟨1,zero_lt_one,fun f g => by rw [one_mul]; exact opNorm_comp_le f g⟩
  rw [add_comm]
  exact (hk.hasFDerivAt _).comp_hasDerivAt t (ha.prodMk hb)

variable [CompleteSpace U] [CompleteSpace V]

def adjointReal : (U →L[ℂ] V) →L[ℝ] (V →L[ℂ] U) where
  toFun := adjoint
  map_add' := map_add adjoint
  map_smul' r a := by
    change adjoint (r • a) = r • adjoint a
    rw [←Complex.coe_smul r, map_smulₛₗ,Complex.conj_ofReal,Complex.coe_smul]
  cont := adjoint.continuous

theorem adjoint_diff {a : ℝ → U →L[ℂ] V} {a' : U →L[ℂ] V} {t : ℝ}
    (ha : HasDerivAt a a' t) :
    HasDerivAt (fun r => adjoint (a r)) (adjoint a') t :=
  adjointReal.hasFDerivAt.comp_hasDerivAt t ha

end Hilbert

end CircleLists.Ordered
