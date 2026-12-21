import PhaseDetection.GlueKernel
import PhaseDetection.LocalExtension
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Integer relations are differences of balanced tables

Use one row for each unit of the positive or negative part of a weight.
Equality of the two incidence sums is equality of every fiber cardinality.
A fiberwise bijection then gives an actual permutation in each column.
-/

namespace PhaseDetection.Local

open Glue Refinement

variable {F V J A : Type*} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup A]
variable {I H : Type*} [Fintype I] [Fintype H]

/-- One integer lattice coordinate for each column and readout value. -/
def incidence [DecidableEq F] (L : J → V →ₗ[F] F) (x : V) : J × F → ℤ :=
  fun t => if L t.1 x = t.2 then 1 else 0

/-- Repeat x according to a nonnegative multiplicity. -/
abbrev Rows (m : V → ℤ) := Σ x, Fin (m x).toNat

omit [AddCommGroup V] in
/-- Splitting integer weights does not change the value in any abelian
group, including groups with torsion. -/
theorem split_weights [Fintype V] (f : V → A) (z : V → ℤ) :
    weighted f z = (∑ i : Rows z, f i.1) - ∑ i : Rows (-z), f i.1 := by
  rw [weighted_apply, Fintype.sum_sigma, Fintype.sum_sigma, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Pi.neg_apply]
  rw [← natCast_zsmul, ← natCast_zsmul, sub_eq_add_neg, ← sub_zsmul, Int.toNat_sub_toNat_neg]

variable [DecidableEq F] {L : J → V →ₗ[F] F}

/-- Equality of integer histograms gives a fiber-preserving equivalence
from output rows to input rows in each column. -/
theorem reindex (X : I → V) (Y : H → V)
    (eq : (∑ i, incidence L (X i)) = ∑ i, incidence L (Y i)) (j : J) :
    ∃ e : H ≃ I, ∀ i, L j (X (e i)) = L j (Y i) := by
  classical
  let f := fun i => L j (Y i)
  let g := fun i => L j (X i)
  have hc (a : F) : Fintype.card {i // f i = a} = Fintype.card {i // g i = a} := by
    have count := congrFun eq.symm (j,a)
    simp only [Finset.sum_apply, incidence, Finset.sum_boole] at count
    rw [Fintype.card_subtype, Fintype.card_subtype]
    exact Int.ofNat_inj.mp count
  let onFiber := fun a => Fintype.equivOfCardEq (hc a)
  exact ⟨Equiv.ofFiberEquiv onFiber, Equiv.ofFiberEquiv_map onFiber⟩

/-- Different row index types are harmless. A single column fixes an
equivalence of the two index sets, and the remaining columns are free
to choose their own permutations. -/
theorem sum_eq_of_incidence_eq [Nonempty J] {Q : QuadraticForm F V}
    (h : Invisible L Q) (X : I → V) (Y : H → V)
    (eq : (∑ i, incidence L (X i)) = ∑ i, incidence L (Y i)) :
    (∑ i, Q (X i)) = ∑ i, Q (Y i) := by
  classical
  choose ρ hρ using reindex X Y eq
  let k := Fintype.card H
  let e : Fin k ≃ H := (Fintype.equivFin H).symm
  obtain ⟨j₀⟩ : Nonempty J := inferInstance
  let d := e.trans (ρ j₀)
  let π := fun j => (e.trans (ρ j)).trans d.symm
  have hm : Match L π π (X ∘ d) (Y ∘ e) := by
    intro j i
    have hp : L j ((Y ∘ e) i) = L j ((X ∘ d) (π j i)) := by
      simp only [Function.comp_apply, π, Equiv.trans_apply, Equiv.apply_symm_apply, hρ]
    exact ⟨hp, hp⟩
  have hd := h k k le_rfl π _ _ hm
  rw [defect, sub_eq_zero] at hd
  rw [← d.sum_comp (fun i => Q (X i)), ← e.sum_comp (fun i => Q (Y i))]
  exact hd

/-- Invisibility kills every integer relation, not just relations whose
coefficients sum to zero in the ground field. -/
theorem kills_relations [Fintype V] [Nonempty J] {Q : QuadraticForm F V}
    (h : Invisible L Q) (ι : F →+ A) (z : V → ℤ)
    (hz : weighted (incidence L) z = 0) : weighted (ι ∘ Q) z = 0 := by
  rw [split_weights, sub_eq_zero] at hz ⊢
  have eq := sum_eq_of_incidence_eq h (fun i : Rows z => i.1)
    (fun i : Rows (-z) => i.1) hz
  simpa only [map_sum, Function.comp_apply] using congrArg ι eq

end PhaseDetection.Local
