module
public import CommutingLifts.BicumulantsInventory

/-!
# The fixed-coloring version of the cycle index formula
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Bicumulants

open Finset Module Cumulants
open scoped Classical

open Equiv Alternant Stock

namespace Frobenius
variable {B R : Type*} [Fintype B] [CommRing R] {n : ℕ}

/-- The alphabet enumerator of labelings fixed by a permutation.
Each cycle has one freely chosen letter. -/
def cycle (R : Type*) [CommRing R] (n : ℕ) (g : Perm B) : MvPolynomial (Fin n) R :=
  enumerate fun w => if g ∈ young w then 1 else 0

def index (n : ℕ) (z : Perm B → R) : MvPolynomial (Fin n) R :=
  ∑ g, MvPolynomial.C (z g) * cycle R n g

def kept (z : Perm B → R) (w : B → Fin n) : R :=
  ∑ g : Perm B, if g ∈ young w then z g else 0

theorem as_enum (n : ℕ) (z : Perm B → R) :
    index n z = enumerate (kept z) := by
  simp only [index,cycle,enumerate,kept,mul_sum,MvPolynomial.C_mul_monomial,map_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro w _
  apply sum_congr rfl
  intro g _
  by_cases h : g ∈ young w <;> simp [h]

end Frobenius

open Frobenius AddMonoidAlgebra

abbrev Gr (K : Type*) [Semiring K] := AddMonoidAlgebra K Bi

def extend (K : Type*) [Field K] : Bivar →+* Gr K :=
  AddMonoidAlgebra.mapRingHom Bi (Int.castRingHom K)

theorem extend_injective (K : Type*) [Field K] [CharZero K] : Function.Injective (extend K) := by
  intro A B h
  apply AddMonoidAlgebra.ext
  ext d
  have he := congrArg (fun x : Gr K => x.coeff d) h
  simpa [extend,coeff_mapRingHom] using he

namespace Packed

variable {B G : Type*} [Fintype B] [Fintype G] (D : Packed B G)
  (K : Type*) [Field K] {n : ℕ}

def gradedTrace (g : Perm B) : Gr K :=
  ∑ d ∈ Iic D.bidegree, single d (LinearMap.trace K _ (D.action d K g))

omit [Fintype G] in
theorem gradedTrace_at (d : Bi) (g : Perm B) :
    (D.gradedTrace K g).coeff d = if d ≤ D.bidegree then
      LinearMap.trace K _ (D.action d K g) else 0 := by
  simp [gradedTrace,coeff_sum,Finsupp.single_apply]

omit [Fintype G] in
theorem kept_trace (u : B → Fin n) (d : Bi) :
    (kept (D.gradedTrace K) u).coeff d = if d ≤ D.bidegree then
        cycleVal (D.action d K) u else 0 := by
  simp only [kept,coeff_sum,_root_.sum_apply,cycleVal]
  by_cases h : d ≤ D.bidegree
  · rw [ite_eq_left h]
    apply sum_congr rfl
    intro g _
    by_cases hg : g ∈ young u <;> simp [hg,D.gradedTrace_at,h]
  · rw [ite_eq_right h]
    apply sum_eq_zero
    intro g _
    by_cases hg : g ∈ young u <;> simp [hg,D.gradedTrace_at,h]

theorem trace_collect (u : B → Fin n) :
    collect (kept (D.gradedTrace K)) u =
      Fintype.card (Perm B) • extend K (D.youngCoeff K u) := by
  apply AddMonoidAlgebra.ext
  ext d
  simp only [collect,coeff_sum,_root_.sum_apply,kept_trace,coeff_smul,_root_.smul_apply,
    extend,coeff_mapRingHom,Int.coe_castRingHom,youngCoeff_at]
  rw [sum_ite_irrel,← Nat.cast_smul_eq_nsmul K,smul_eq_mul]
  by_cases h : d ≤ D.bidegree
  · simp only [h,ite_true]
    exact collect_trace (D.action d K) u
  · simp [h]

theorem cycle_index [CharZero K] (n : ℕ) :
    index n (D.gradedTrace K) =
      Fintype.card (Perm B) • MvPolynomial.map (extend K) (D.frob K n) := by
  rw [as_enum]
  apply ext_fun
  intro r
  rw [coeff_smul,_root_.smul_apply,MvPolynomial.coeff_map]
  by_cases h : (∑ i, r i) = Fintype.card B
  · obtain ⟨w,rfl⟩ := realize _ h
    rw [D.frob_coeff,coeff_inventory,D.trace_collect]
  · rw [frob,outside _ _ h,outside _ _ h,map_zero,smul_zero]

end Packed

end Bicumulants

end
end CommutingLifts
