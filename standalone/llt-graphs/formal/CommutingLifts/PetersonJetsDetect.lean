module
public import CommutingLifts.PetersonJetsAlternating
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Independent simultaneous kernel vectors and the alternating projector
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace PetersonJets

open Finset
open scoped Classical

namespace Seven

open TensorProduct Module

variable {S : Type*} [CommRing S] [Algebra ℚ S]

def entry (b : Basis (Fin 7) ℚ S) (i j : Fin 7) : S ⊗[ℚ] S →ₗ[ℚ] ℚ :=
  (TensorProduct.lid ℚ ℚ).toLinearMap.comp (TensorProduct.map (b.coord i) (b.coord j))

theorem entry_alt (b : Basis (Fin 7) ℚ S) (i j k l : Fin 7) :
    entry b i j (alt (b k) (b l)) =
    (if k = i then 1 else 0) * (if l = j then 1 else 0) -
    (if l = i then 1 else 0) * (if k = j then 1 else 0) := by
  simp [entry, alt, Basis.coord_apply, Finsupp.single_apply, eq_comm]

def read (b : Basis (Fin 7) ℚ S) (i : Fin 4) : S ⊗[ℚ] S →ₗ[ℚ] ℚ :=
  entry b (![2,5,3,6] i) (![3,4,4,4] i)

variable (p q : S) (b : Basis (Fin 7) ℚ S)

theorem detected (hb : ⇑b = ![1, p, p ^ 2, p ^ 3, p ^ 4, q, p * q]) (i j : Fin 4) :
    read b i (witness p q j) = if i = j then 1 else 0 := by
  have he : witness p q =
      ![-alt (b 1) (b 4) + (3 : ℚ) • alt (b 5) (b 6) + alt (b 2) (b 3),
        alt (b 5) (b 4) + alt (b 3) (b 6), alt (b 3) (b 4), alt (b 6) (b 4)] := by
    simp [hb, witness]
  rw [he]
  fin_cases i <;> fin_cases j <;> simp [read, entry_alt]

theorem independent (hb : ⇑b = ![1, p, p ^ 2, p ^ 3, p ^ 4, q, p * q]) :
    LinearIndependent ℚ (witness p q) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  have h := congrArg (read b i) hc
  simpa [map_sum, detected p q b hb] using h

def alternatingKernel : Submodule ℚ (S ⊗[ℚ] S) :=
  (LinearMap.ker (deriv p) ⊓ LinearMap.ker (deriv q)) ⊓
    LinearMap.ker ((TensorProduct.comm ℚ S S).toLinearMap + LinearMap.id)

theorem kernel_witnesses (hp : p ^ 5 = 0) (hpq : p ^ 2 * q = 0)
    (hq : q * q = (-1 / 3 : ℚ) • p ^ 4) (i : Fin 4) :
    witness p q i ∈ alternatingKernel p q := by
  simp [alternatingKernel, killed_P p q hp hpq, killed_Q p q hp hpq hq, alternating]

theorem four (hb : ⇑b = ![1, p, p ^ 2, p ^ 3, p ^ 4, q, p * q])
    (hp : p ^ 5 = 0) (hpq : p ^ 2 * q = 0) (hq : q * q = (-1 / 3 : ℚ) • p ^ 4) :
    4 ≤ finrank ℚ (alternatingKernel p q) := by
  let _ : Module.Finite ℚ (S ⊗[ℚ] S) := Module.Finite.of_basis (b.tensorProduct b)
  let v : Fin 4 → alternatingKernel p q :=
    fun i => ⟨witness p q i, kernel_witnesses p q hp hpq hq i⟩
  have hi : LinearIndependent ℚ v := by
    apply LinearIndependent.of_comp (alternatingKernel p q).subtype
    exact independent p q b hb
  simpa using hi.fintype_card_le_finrank

end Seven

end PetersonJets

end
end CommutingLifts
