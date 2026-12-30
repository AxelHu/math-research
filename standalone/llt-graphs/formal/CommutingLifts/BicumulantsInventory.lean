module
public import CommutingLifts.BicumulantsAverages

/-!
# Integral Frobenius characteristic and the Vandermonde coefficient
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Bicumulants

open Finset Module Cumulants
open scoped Classical

open Equiv Alternant
namespace Frobenius

variable {B R : Type*} [Fintype B] [CommRing R] {n : ℕ}

def rep (w : B → Fin n) : B → Fin n :=
  (realize _ (mass w)).choose

theorem inventory (w : B → Fin n) : freq (rep w) = freq w :=
  (realize _ (mass w)).choose_spec

theorem rep_eq {u v : B → Fin n} (h : freq u = freq v) : rep u = rep v := by
  unfold rep
  congr
  simp only [h]

/-- Place the entire coefficient at one representative of each inventory. -/
def once (F : (B → Fin n) → R) (w : B → Fin n) : R :=
  if w = rep w then F w else 0

theorem collect_once (F : (B → Fin n) → R) (hf : ∀ u v, freq u = freq v → F u = F v) :
    collect (once F) = F := by
  funext w
  rw [← fiber_sum _ (fun u => freq u = freq w) w fun _ => Iff.rfl]
  rw [sum_eq_single_of_mem (rep w) (mem_univ _)]
  · rw [ite_eq_left (inventory w),once,ite_eq_left (rep_eq (inventory w)).symm]
    exact hf _ _ (inventory w)
  · intro u _ hu
    by_cases he : freq u = freq w
    · rw [ite_eq_left he,once,rep_eq he,ite_eq_right hu]
    · rw [ite_eq_right he]

end Frobenius
open Frobenius AddMonoidAlgebra

namespace Packed

variable {B G : Type*} [Fintype B] [Fintype G] (D : Packed B G)
  (K : Type*) [Field K] {n : ℕ}

def youngCoeff (w : B → Fin n) : Bivar :=
  ∑ d ∈ Iic D.bidegree, single d (Alternant.rank (D.action d K) w)

def frob (n : ℕ) : MvPolynomial (Fin n) Bivar :=
  enumerate (once (D.youngCoeff K))

theorem collected [CharZero K] (n : ℕ) :
    collect (once (D.youngCoeff K (n := n))) = D.youngCoeff K :=
  collect_once _ fun _ _ h => sum_congr rfl fun _ _ => congrArg _ (rank_same _ h)

theorem frob_coeff [CharZero K] (u : B → Fin n) :
    (D.frob K n).coeff (expVec (freq u)) = D.youngCoeff K u := by
  rw [frob,coeff_inventory,D.collected]

theorem frob_symmetric [CharZero K] (n : ℕ) :
    Alternant.Symmetric (D.frob K n) := by
  apply symmetric
  rw [D.collected]
  intro σ u
  exact sum_congr rfl fun d _ => congrArg _ (rank_relabel _ u σ)

omit [Fintype G] in
theorem youngCoeff_at (u : B → Fin n) (d : Bi) :
    (D.youngCoeff K u).coeff d =
      if d ≤ D.bidegree then Alternant.rank (D.action d K) u else 0 := by
  simp [youngCoeff,coeff_sum,Finsupp.single_apply]

theorem frob_schur [CharZero K] (a : Fin n → ℕ) :
    schurCoeff a (D.frob K n) = D.schur K a := by
  rw [frob,coefficient,D.collected]
  apply AddMonoidAlgebra.ext
  ext d
  rw [D.schur_coeff]
  simp only [extract,coeff_sum,coeff_smul,_root_.sum_apply,_root_.smul_apply]
  by_cases h : d ≤ D.bidegree
  · rw [ite_eq_left h]
    apply sum_congr rfl
    intro σ _
    rw [readout,readout]
    split <;> simp [youngCoeff_at,h]
  · rw [ite_eq_right h]
    apply sum_eq_zero
    intro σ _
    rw [readout]
    split <;> simp [youngCoeff_at,h]

end Packed

end Bicumulants

end
end CommutingLifts
