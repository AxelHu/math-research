import CayleyGame.Beta
import Mathlib.Tactic.Group

/-!
# Commutator restrictions on the normalized array

Comparing the two expansions of b((de)i,u) gives a translation
law in every commutator direction. A central commutator therefore
has zero diagonal. Conjugation on a commutator direction is
self-adjoint for the restricted pairing.
-/

namespace CayleyGame

open scoped commutatorElement

variable {H R : Type*} [Group H] [CommRing R]

namespace ArrayLaw

variable (a : ArrayLaw H R)

lemma exchange (d e i u : H) :
    a.b i (d*e*u) - a.b i (d*e) = a.b i (e*d*u) - a.b i (e*d) := by
  have ht := a.law (d*e) i u
  rw [mul_assoc d e i] at ht
  rw [mul_assoc e d u]
  linear_combination -ht + a.law d (e*i) u - a.law d e u +
    a.law e i (d*u) - a.law e i d

lemma comm_right (d e i u : H) :
    a.b i (⁅d,e⁆*u) = a.b i ⁅d,e⁆ + a.b i u := by
  have hx (v : H) : a.b i (⁅d,e⁆*v) - a.b i (d*e) = a.b i v - a.b i (e*d) := by
    have h := a.exchange d e i ((e*d)⁻¹*v)
    rw [mul_inv_cancel_left, ← mul_assoc (d*e), mul_inv_rev, ← mul_assoc,
      ← commutatorElement_def] at h
    exact h
  have he := hx 1
  rw [mul_one, a.right] at he
  linear_combination hx u - he

lemma comm_left (d e i u : H) :
    a.b (⁅d,e⁆*i) u = a.b ⁅d,e⁆ u + a.b i u := by
  rw [a.law, a.comm_right]
  ring

lemma central_comm (d e : H) (hc : ∀ i : H, i * ⁅d,e⁆ = ⁅d,e⁆ * i) :
    a.b ⁅d,e⁆ ⁅d,e⁆ = 0 := by
  have ha (i j : H) : a.b (i*j) ⁅d,e⁆ = a.b i ⁅d,e⁆ + a.b j ⁅d,e⁆ := by
    rw [a.law, hc, a.comm_right]
    ring
  let f : H →* Multiplicative R :=
    MonoidHom.mk' (fun i => Multiplicative.ofAdd (a.b i ⁅d,e⁆))
      (fun i j => congrArg Multiplicative.ofAdd (ha i j))
  have hf : f ⁅d,e⁆ = 1 := by rw [map_commutatorElement, (Commute.all _ _).commutator_eq]
  exact congrArg Multiplicative.toAdd hf

lemma conjugate_comm (d e h : H) :
    a.b (h * ⁅d,e⁆ * h⁻¹) ⁅d,e⁆ = a.b ⁅d,e⁆ (h * ⁅d,e⁆ * h⁻¹) := by
  have hx (i u : H) : a.b (h * ⁅d,e⁆ * h⁻¹ * i) u =
      a.b (h * ⁅d,e⁆ * h⁻¹) u + a.b i u := by
    rw [conjugate_commutatorElement, a.comm_left]
  have hy (i u : H) : a.b i (h * ⁅d,e⁆ * h⁻¹ * u) =
      a.b i (h * ⁅d,e⁆ * h⁻¹) + a.b i u := by
    rw [conjugate_commutatorElement, a.comm_right]
  have he := hx h ⁅d,e⁆
  have hf := hy ⁅d,e⁆ h
  rw [inv_mul_cancel_right, a.law] at he
  rw [inv_mul_cancel_right] at hf
  linear_combination -he + hf

end ArrayLaw
end CayleyGame
