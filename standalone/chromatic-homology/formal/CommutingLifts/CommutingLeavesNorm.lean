module
public import CommutingLifts.CommutingLeavesTrace

/-!
# Zeroth Tate cohomology and stable maps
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

def fixed (A : Lattice R G) : Submodule R A.V where
  carrier := {x | ∀ g, A.ρ g x = x}
  zero_mem' g := map_zero _
  add_mem' {x y} hx hy g := by rw [map_add, hx, hy]
  smul_mem' c x hx g := by rw [map_smul, hx]

def onFixed {f : Lin A B} (hf : Inter f) : A.fixed →ₗ[R] B.fixed :=
  (f.comp A.fixed.subtype).codRestrict _ (fun x g => by
    change B.ρ g (f x.val) = _
    rw [← hf, x.property]
    rfl)

variable [Fintype G]

def norm (A : Lattice R G) : A.V →ₗ[R] A.fixed :=
  (∑ g : G, A.ρ g).codRestrict _ (fun x h => by
    rw [LinearMap.sum_apply, map_sum]
    simp only [← mul_act]
    exact Equiv.sum_comp (Equiv.mulLeft h) (fun g => A.ρ g x))

lemma norm_apply (x : A.V) : (A.norm x).val = ∑ g : G, A.ρ g x := by
  exact LinearMap.sum_apply _ _ _

lemma norm_fixed (x : A.fixed) : A.norm x.val = Fintype.card G • x := by
  apply Subtype.ext
  rw [norm_apply]
  simp [show ∀ g, A.ρ g x.val = x.val from x.property]

lemma trace_fixed {f : Lin A B} (hf : Null f) (x : A.fixed) :
    ∃ y, (B.norm y).val = f x.val := by
  obtain ⟨t,rfl⟩ := hf
  refine ⟨t x.val, ?_⟩
  rw [norm_apply, tr_apply]
  simp only [show ∀ g, A.ρ g x.val = x.val from x.property]

lemma weak_norm (ha : A.Weak) : Function.Surjective A.norm := by
  intro x
  obtain ⟨y,h⟩ := trace_fixed ha x
  exact ⟨y, Subtype.ext h⟩

theorem norm_inter {f : Lin A B} (hf : Inter f) (x : A.V) :
    onFixed hf (A.norm x) = B.norm (f x) := by
  apply Subtype.ext
  change f (A.norm x).val = (B.norm (f x)).val
  rw [norm_apply, norm_apply, map_sum]
  exact sum_congr rfl fun g _ => hf g _

/-- The obstruction to expressing fixed elements as norms. -/
abbrev Defect (A : Lattice R G) := A.fixed ⧸ LinearMap.range A.norm

def modNorm (A : Lattice R G) : A.fixed →ₗ[R] A.Defect := (LinearMap.range A.norm).mkQ

theorem modNorm_eq (x y : A.fixed) :
    A.modNorm x = A.modNorm y ↔ ∃ z, A.norm z = x-y := by
  rw [← sub_eq_zero, ← map_sub, modNorm, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  rfl

lemma onFixed_maps {f : Lin A B} (hf : Inter f) :
    LinearMap.range A.norm ≤ (LinearMap.range B.norm).comap (onFixed hf) := by
  rintro _ ⟨x,rfl⟩
  exact ⟨f x, (norm_inter hf x).symm⟩

def onDefect {f : Lin A B} (hf : Inter f) : A.Defect →ₗ[R] B.Defect :=
  (LinearMap.range A.norm).mapQ (LinearMap.range B.norm) (onFixed hf) (onFixed_maps hf)

theorem onDefect_mk {f : Lin A B} (hf : Inter f) (x : A.fixed) :
    onDefect hf (A.modNorm x) = B.modNorm (onFixed hf x) := rfl

theorem defect_left {f : Lin A B} {g : Lin B A}
    (hf : Inter f) (hg : Inter g) (h : Null (g.comp f - LinearMap.id)) :
    Function.LeftInverse (onDefect hg) (onDefect hf) := by
  intro z
  obtain ⟨x,rfl⟩ := (LinearMap.range A.norm).mkQ_surjective z
  change onDefect hg (onDefect hf (A.modNorm x)) = A.modNorm x
  rw [onDefect_mk, onDefect_mk, modNorm_eq]
  obtain ⟨y,hy⟩ := trace_fixed h x
  exact ⟨y, Subtype.ext hy⟩

theorem Stable.defect (h : Stable A B) : Nonempty (A.Defect ≃ₗ[R] B.Defect) := by
  obtain ⟨f,g,hf,hg,h₁,h₂⟩ := h
  exact ⟨LinearEquiv.ofLinearMap (onDefect hf) (onDefect hg)
    (LinearMap.ext (defect_left hg hf h₂)) (LinearMap.ext (defect_left hf hg h₁))⟩

lemma norm_full_iff : Function.Surjective A.norm ↔ Subsingleton A.Defect := by
  rw [← LinearMap.range_eq_top]
  exact Submodule.Quotient.subsingleton_iff.symm

end Lattice

end CommutingLeaves

end
end CommutingLifts
