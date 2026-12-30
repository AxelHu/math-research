module
public import CommutingLifts.CommutingLeavesStar

/-!
# All Pascal rows split off the Killing module and first adjoint homology
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace CommutingLeaves

open Finset
open scoped Classical

abbrev Plane := (ℕ × ℕ) →₀ ℤ

def point : ℕ → ℕ → Plane
  | i+1, j+1 => Finsupp.single (i,j) 1
  | _, _ => 0

def rowRelations : Submodule ℤ Plane :=
  Submodule.span ℤ (Set.range (diagonal point))

abbrev Rows := Plane ⧸ rowRelations

def generator (i j : ℕ) : Rows := rowRelations.mkQ (point i j)

theorem generator_ok : Admissible generator where
  left j := map_zero _
  right i := by cases i <;> exact map_zero _
  relations n := by
    change diagonal (fun i j => rowRelations.mkQ.toAddMonoidHom (point i j)) n = 0
    rw [← diagonal_map]
    exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span ⟨n, rfl⟩)

variable {T : Type*} [AddCommGroup T] (a : ℕ → ℕ → T)

def extendPlane : Plane →ₗ[ℤ] T :=
  Finsupp.lift T ℤ (ℕ × ℕ) (fun v => a (v.1+1) (v.2+1))

theorem extendPlane_point (h : Admissible a) (i j : ℕ) :
    extendPlane a (point i j) = a i j := by
  cases i with
  | zero => simp [point, h.left]
  | succ i =>
    cases j with
    | zero => simp [point, h.right]
    | succ j => exact lift_basis (fun v : ℕ × ℕ => a (v.1+1) (v.2+1)) (i,j)

def extend (h : Admissible a) : Rows →ₗ[ℤ] T :=
  rowRelations.liftQ (extendPlane a) (by
    apply Submodule.span_le.mpr
    rintro _ ⟨n,rfl⟩
    change (extendPlane a).toAddMonoidHom (diagonal point n) = 0
    rw [diagonal_map]
    simp only [LinearMap.toAddMonoidHom_coe, extendPlane_point a h]
    exact h.relations n)

@[simp] theorem extend_generator (h : Admissible a) (i j : ℕ) :
    extend a h (generator i j) = a i j :=
  extendPlane_point a h i j

@[ext] theorem rows_ext {f g : Rows →ₗ[ℤ] T}
    (h : ∀ i j, f (generator i j) = g (generator i j)) : f = g := by
  have he : f.comp rowRelations.mkQ = g.comp rowRelations.mkQ := by
    refine Finsupp.lhom_ext' fun ij => ?_
    exact LinearMap.ext_ring (h (ij.1+1) (ij.2+1))
  apply LinearMap.ext
  intro v
  obtain ⟨q,rfl⟩ := rowRelations.mkQ_surjective v
  exact LinearMap.congr_fun he q

def inclusion : Rows →ₗ[ℤ] Killing Hub := extend symbol symbol_admissible

def cycles : Rows →ₗ[ℤ] HOne Hub := (toAdjoint Hub).comp inclusion

def readKilling : Killing Hub →ₗ[ℤ] Rows :=
  (orderedTest generator generator_ok).comp (toOrdered Hub)

def readCycles : HOne Hub →ₗ[ℤ] Rows :=
  (orderedTest generator generator_ok).comp (HOne Hub).subtype

@[simp] theorem inclusion_generator (i j : ℕ) : inclusion (generator i j) = symbol i j :=
  extend_generator _ _ i j

theorem splitKilling : readKilling.comp inclusion = LinearMap.id := by
  apply rows_ext
  intro i j
  rw [LinearMap.comp_apply, inclusion_generator]
  exact detects generator generator_ok i j

theorem splitAdjoint : readCycles.comp cycles = LinearMap.id := splitKilling

theorem inclusion_injective : Function.Injective inclusion :=
  Function.LeftInverse.injective (g := readKilling) (LinearMap.congr_fun splitKilling)

theorem cycles_injective : Function.Injective cycles :=
  Function.LeftInverse.injective (g := readCycles) (LinearMap.congr_fun splitAdjoint)

end CommutingLeaves

end
end CommutingLifts
