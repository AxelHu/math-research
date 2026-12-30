module
public import CommutingLifts.CommutingLeavesTail
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.LinearAlgebra.Isomorphisms

/-!
# The torsion in fixed homology as a norm obstruction
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace CommutingLeaves

open Finset
open scoped Classical

namespace Lattice

variable {R G : Type} [CommRing R] [Group G]
variable {A B C D E F : Lattice R G}

/-- A covered, saturated boundary group B inside a cycle group Z. -/
structure Boundary (T B Z : Lattice R G) where
  i : Lin B Z
  q : Lin T B
  hi : Inter i
  hq : Inter q
  inj : Function.Injective i
  surj : Function.Surjective q
  sat (c : R) (x : Z.V) : c ≠ 0 → c • x ∈ LinearMap.range i → x ∈ LinearMap.range i

namespace Boundary
variable {T Z : Lattice R G} (a : Boundary T B Z)

def differential : T.fixed →ₗ[R] Z.fixed := (onFixed a.hi).comp (onFixed a.hq)

abbrev H := Z.fixed ⧸ LinearMap.range a.differential

def cls : Z.fixed →ₗ[R] a.H := (LinearMap.range a.differential).mkQ

theorem cls_zero (x : Z.fixed) :
    a.cls x = 0 ↔ ∃ t : T.fixed, a.differential t = x := Submodule.Quotient.mk_eq_zero _

theorem fixed_lift (x : Z.fixed) (hx : x.val ∈ LinearMap.range a.i) :
    ∃ y : B.fixed, onFixed a.hi y = x := by
  obtain ⟨y,hy⟩ := hx
  have he : y ∈ B.fixed := by
    intro g
    apply a.inj
    rw [a.hi, hy, x.property]
  exact ⟨⟨y,he⟩,Subtype.ext hy⟩

variable [Fintype G]

def toH : B.Defect →ₗ[R] a.H :=
  (LinearMap.range B.norm).liftQ (a.cls.comp (onFixed a.hi)) (by
    rintro _ ⟨y,rfl⟩
    obtain ⟨t,rfl⟩ := a.surj y
    change a.cls (onFixed a.hi (B.norm (a.q t))) = 0
    rw [cls_zero, ← norm_inter a.hq]
    exact ⟨T.norm t,rfl⟩)

lemma toH_modNorm (y : B.fixed) :
    a.toH (B.modNorm y) = a.cls (onFixed a.hi y) := rfl

theorem toH_injective (h : Function.Surjective T.norm) : Function.Injective a.toH := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  obtain ⟨z,rfl⟩ := (LinearMap.range B.norm).mkQ_surjective v
  change a.toH (B.modNorm z) = 0 at hv
  rw [toH_modNorm, cls_zero] at hv
  obtain ⟨w,hw⟩ := hv
  obtain ⟨t,rfl⟩ := h w
  rw [differential, LinearMap.comp_apply, norm_inter a.hq] at hw
  exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨a.q t, Subtype.ext (a.inj (congrArg Subtype.val hw))⟩

theorem toH_killed (v : B.Defect) : Fintype.card G • a.toH v = 0 := by
  obtain ⟨z,rfl⟩ := (LinearMap.range B.norm).mkQ_surjective v
  change Fintype.card G • a.toH (B.modNorm z) = 0
  have hz : B.modNorm (B.norm z.val) = 0 :=
    (Submodule.Quotient.mk_eq_zero (LinearMap.range B.norm)).mpr ⟨z.val,rfl⟩
  rw [← map_nsmul, ← map_nsmul, ← norm_fixed, hz, map_zero]

variable [IsDomain R]

theorem lift_torsion (v : Submodule.torsion R a.H) :
    ∃ y : B.Defect, a.toH y = v.val := by
  obtain ⟨c,hc⟩ := (Submodule.mem_torsion_iff v.val).mp v.property
  obtain ⟨x,hx⟩ := (LinearMap.range a.differential).mkQ_surjective v.val
  change c.val • v.val = 0 at hc
  change a.cls x = v.val at hx
  rw [← hx, ← map_smul, cls_zero] at hc
  obtain ⟨y,hy⟩ := hc
  have hin : x.val ∈ LinearMap.range a.i :=
    a.sat c.val x.val (mem_nonZeroDivisors_iff_ne_zero.mp c.property)
      ⟨a.q y.val, congrArg Subtype.val hy⟩
  obtain ⟨w,rfl⟩ := a.fixed_lift x hin
  exact ⟨B.modNorm w,hx⟩

variable [CharZero R]

theorem toH_torsion (v : B.Defect) : a.toH v ∈ Submodule.torsion R a.H := by
  rw [Submodule.mem_torsion_iff]
  have h : (Fintype.card G : R) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine ⟨⟨_, mem_nonZeroDivisors_iff_ne_zero.mpr h⟩, ?_⟩
  change (Fintype.card G : R) • a.toH v = 0
  rw [Nat.cast_smul_eq_nsmul, toH_killed]

def torEquiv (h : Function.Surjective T.norm) :
    B.Defect ≃ₗ[R] Submodule.torsion R a.H :=
  LinearEquiv.ofBijective (a.toH.codRestrict _ a.toH_torsion) (by
    constructor
    · intro x y he
      exact a.toH_injective h (congrArg Subtype.val he)
    · intro z
      obtain ⟨y,hy⟩ := a.lift_torsion z
      exact ⟨y,Subtype.ext hy⟩)

end Boundary

variable {Z : Lattice R G} [Fintype G] [IsDomain R] [CharZero R]

/-- Torsion in H of the fixed complex, with the first incoming group
at distance zero, and a unique possibly non-projective term. -/
theorem exceptional_torsion (t : Tail R G) (a : Boundary (t.T 0) (t.B 0) Z)
    (hn : Function.Surjective (t.T 0).norm) (hb : t.Bounded) (q : ℕ)
    (hw : ∀ i, i ≠ q → (t.T i).Weak) :
    Nonempty (Submodule.torsion R a.H ≃ₗ[R] (t.T q).tate q) :=
  (t.one_exception hb q hw).map fun e => (a.torEquiv hn).symm.trans e

theorem no_torsion (t : Tail R G) (a : Boundary (t.T 0) (t.B 0) Z)
    (hb : t.Bounded) (hw : ∀ i, (t.T i).Weak) :
    Subsingleton (Submodule.torsion R a.H) := by
  let := t.no_exception hb hw
  exact (a.torEquiv (weak_norm (hw 0))).symm.injective.subsingleton

end Lattice

end CommutingLeaves

end
end CommutingLifts
