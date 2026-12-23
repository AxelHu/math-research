import CutOverlaps.PlaceSelectFieldShift
import Mathlib.LinearAlgebra.Lagrange

noncomputable section
open Set Filter
open scoped Classical
namespace CutOverlaps.PlaceSelect.FieldTools

open Polynomial

variable {R : Type} [CommRing R] [IsDomain R] [Countable R]

/-- Interpolate after imposing a degree bound. Each coefficient is
recovered by a controlled linear combination of embeddings. -/
theorem extract (u : R[X] →+* ℂ) (hu : Function.Injective u) (n m : ℕ) :
    ∃ f : ℂ → ℂ, Controlled f ∧
      ∀ p : R[X], p.natDegree < n → f (u p) = u (C (p.coeff m)) := by
  choose σ e using shifted u hu
  let z (i : Fin n) := u X + i.val
  let b (i : Fin n) := (Lagrange.basis Finset.univ z i).coeff m
  let k (i : Fin n) (x : ℂ) := b i * σ i.val x
  have inj : Function.Injective z :=
    fun i j eq => Fin.ext (Nat.cast_injective (add_left_cancel eq))
  refine ⟨_,Controlled.sum Finset.univ k (fun i => (Controlled.hom _).scale _),?_⟩
  intro p small
  have bound : (p.map (u.comp C)).degree <
      ((Finset.univ : Finset (Fin n)).card : WithBot ℕ) := by
    rw [Finset.card_univ,Fintype.card_fin]
    exact degree_le_natDegree.trans_lt
      (WithBot.coe_lt_coe.mpr (natDegree_map_le.trans_lt small))
  have eq := congrArg (fun q : ℂ[X] => q.coeff m)
    (Lagrange.eq_interpolate inj.injOn bound)
  dsimp only at eq
  rw [coeff_map,Lagrange.interpolate_apply,finset_sum_coeff] at eq
  refine Eq.trans ?_ eq.symm
  apply Finset.sum_congr rfl
  intro i _
  dsimp only [k,b,z]
  rw [coeff_C_mul,e,mul_comm]

end CutOverlaps.PlaceSelect.FieldTools
