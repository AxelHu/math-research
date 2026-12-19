import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.Tactic

/-! Orthogonality for equal subdivisions of a circle. -/

noncomputable section
namespace Visible
open Finset Complex
open scoped ComplexConjugate

def root (N : ℕ) := Complex.exp (2*Real.pi*Complex.I/(N:ℂ))
def mode {N : ℕ} (i : Fin N) := root N ^ (i:ℕ)
def wave {N : ℕ} (i k : Fin N) := mode i ^ (k:ℕ)

variable {N : ℕ}

theorem unit_conj {z : ℂ} (hz : ‖z‖=1) : z*conj z=1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq,hz]
  norm_num

theorem mode_power (i : Fin N) : mode i ^ N=1 := by
  have h : IsPrimitiveRoot (root N) N := isPrimitiveRoot_exp N (by have := i.isLt; omega)
  rw [mode,←pow_mul,mul_comm,pow_mul,h.pow_eq_one,one_pow]

theorem mode_norm (i : Fin N) : ‖mode i‖=1 :=
  norm_eq_one_of_pow_eq_one (mode_power i) (by have := i.isLt; omega)

theorem wave_norm (i k : Fin N) : ‖wave i k‖=1 := by
  rw [wave,norm_pow,mode_norm,one_pow]

theorem wave_flip (i k : Fin N) : wave i k=wave k i := by
  unfold wave mode
  rw [←pow_mul,←pow_mul,mul_comm]

theorem modes_injective : Function.Injective (mode (N:=N)) := by
  intro i j h
  have hp : IsPrimitiveRoot (root N) N := isPrimitiveRoot_exp N (by have := i.isLt; omega)
  exact Fin.ext (hp.pow_inj i.isLt j.isLt h)

theorem orthogonal_modes (i j : Fin N) :
    ∑ k : Fin N, wave i k*conj (wave j k) = if i=j then (N:ℂ) else 0 := by
  by_cases he : i=j
  · subst j
    simp [unit_conj (wave_norm i _)]
  rw [if_neg he]
  let z := mode i*conj (mode j)
  have hn : z≠1 := by
    intro hz
    have h := congrArg (fun t : ℂ => t*mode j) hz
    change (mode i*conj (mode j))*mode j=1*mode j at h
    rw [mul_assoc,mul_comm (conj _),unit_conj (mode_norm j),mul_one,one_mul] at h
    exact he (modes_injective h)
  have hp : z^N=1 := by
    unfold z
    rw [mul_pow,←map_pow,mode_power,mode_power,map_one,one_mul]
  have hw (k : Fin N) : wave i k*conj (wave j k)=z^(k:ℕ) := by
    unfold wave z
    rw [map_pow,mul_pow]
  simp_rw [hw]
  rw [Fin.sum_univ_eq_sum_range (fun k => z^k)]
  exact (mul_eq_zero.mp (by rw [geom_sum_mul,hp,sub_self] :
    (∑ k∈range N, z^k)*(z-1)=0)).resolve_right (sub_ne_zero.mpr hn)

end Visible
