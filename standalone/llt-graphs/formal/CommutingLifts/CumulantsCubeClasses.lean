module
public import CommutingLifts.CumulantsCubeLayers

/-!
# Cohomology of a signed cube and explicit equivariant representatives
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Cube
open Vertex
open scoped Classical

variable {K : Type*} [CommRing K] {n : ℕ}

namespace Box
variable {X Y : Box K n} {B D : Box K (n+1)}

variable (X) (p : ℕ)
def cycles : Submodule K X.All where
  carrier := {x | X.proj p x = x ∧ X.diff x = 0}
  zero_mem' := ⟨map_zero _,map_zero _⟩
  add_mem' := by
    rintro x y ⟨hx,dx⟩ ⟨hy,dy⟩
    exact ⟨by rw [map_add,hx,hy],by rw [map_add,dx,dy,add_zero]⟩
  smul_mem' := by
    rintro r x ⟨hx,dx⟩
    exact ⟨by rw [map_smul,hx],by rw [map_smul,dx,smul_zero]⟩

def boundaries : Submodule K (X.cycles p) :=
  X.diff.range.comap (X.cycles p).subtype

abbrev H := X.cycles p ⧸ X.boundaries p

theorem is_boundary (v : X.cycles p) :
    v ∈ X.boundaries p ↔ ∃ u, X.proj ((p : ℤ)-1) u = u ∧ X.diff u = v.val := by
  constructor
  · rintro ⟨x,hx⟩
    exact boundary_preimage p _ v.property.1 x hx
  · rintro ⟨x,_,hx⟩
    exact ⟨x,hx⟩

variable {X} {f : X.Family X}

def cycleMap (hf : Compatible f) : Module.End K (X.cycles p) :=
  (pointwise f).restrict (by
    intro x hx
    exact ⟨by rw [project_maps,hx.1],by rw [natural hf,hx.2,map_zero]⟩)

def act (hf : Compatible f) : Module.End K (X.H p) :=
  Submodule.mapQ _ _ (cycleMap p hf) (by
    rintro v ⟨u,hu⟩
    change X.diff u = v.val at hu
    exact ⟨pointwise f u,by rw [natural hf,hu]; rfl⟩)

variable (X) (M : Type*) [AddCommGroup M] [Module K M]

/-- An explicit system of representatives modulo coboundaries. -/
structure Representatives where
  rep : M →ₗ[K] X.All
  degree : ∀ m, X.proj p (rep m) = rep m
  closed : ∀ m, X.diff (rep m) = 0
  detect : ∀ m u, X.diff u = rep m → m = 0
  cover : ∀ x, X.proj p x = x → X.diff x = 0 → ∃ m u, x = rep m + X.diff u

namespace Representatives
variable {p X M} (S : Representatives X p M)

def lift : M →ₗ[K] X.cycles p :=
  S.rep.codRestrict _ fun x => ⟨S.degree x,S.closed x⟩

def readout : M →ₗ[K] X.H p :=
  (X.boundaries p).mkQ.comp S.lift

theorem faithful : Function.Injective S.readout := by
  apply LinearMap.ker_eq_bot.mp
  apply le_bot_iff.mp
  intro m hm
  have hx : Submodule.Quotient.mk (S.lift m) = (0 : X.H p) := LinearMap.mem_ker.mp hm
  obtain ⟨u,hu⟩ := (Submodule.Quotient.mk_eq_zero _).mp hx
  exact S.detect _ _ hu

theorem spans : Function.Surjective S.readout := by
  intro y
  obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective _ y
  obtain ⟨m,u,hu⟩ := S.cover x.val x.property.1 x.property.2
  refine ⟨m,Eq.symm ?_⟩
  change (X.boundaries p).mkQ x = (X.boundaries p).mkQ (S.lift m)
  rw [← sub_eq_zero,← map_sub,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  refine ⟨u,?_⟩
  change X.diff u = x.val - S.rep m
  rw [hu,add_sub_cancel_left]

def equiv : M ≃ₗ[K] X.H p := LinearEquiv.ofBijective S.readout ⟨S.faithful,S.spans⟩

theorem equivariant {a : X.Family X} (ha : Compatible a) (b : Module.End K M)
    (he : ∀ m, pointwise a (S.rep m) = S.rep (b m)) (m : M) :
    act p ha (S.equiv m) = S.equiv (b m) := by
  have h : cycleMap p ha (S.lift m) = S.lift (b m) := Subtype.ext (he m)
  exact congrArg (X.boundaries p).mkQ h

end Representatives
end Box
end Cube

end Cumulants

end
end CommutingLifts
