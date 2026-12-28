module
public import CommutingLifts.CumulantsEuler

/-!
# Cokernels and natural cochain morphisms
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants
namespace Cochains
open LinearMap
variable {R : Type*} [CommRing R]
    {V : ℕ → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)]
    {A : Cochains R V}
    {W : ℕ → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module R (W i)]
    {B : Cochains R W}
    {U : ℕ → Type*} [∀ i, AddCommGroup (U i)] [∀ i, Module R (U i)]
    {C : Cochains R U}

abbrev Coker (A : Cochains R V) (i : ℕ) := V (i+1) ⧸ LinearMap.range (A.d i)
abbrev cls (A : Cochains R V) (i : ℕ) : V (i+1) →ₗ[R] A.Coker i := (A.d i).range.mkQ

theorem cls_zero (i : ℕ) (v : V (i+1)) :
    A.cls i v = 0 ↔ ∃ u, A.d i u = v := Submodule.Quotient.mk_eq_zero _

theorem cls_surj (i : ℕ) : Function.Surjective (A.cls i) := Submodule.mkQ_surjective _

theorem cls_eq (i : ℕ) (v w : V (i+1)) :
    A.cls i v = A.cls i w ↔ ∃ u, A.d i u = v - w := by
  rw [← sub_eq_zero,← map_sub,cls_zero]

/-- A map in the cochain convention with degree -1 placed at index zero. -/
structure Morph (A : Cochains R V) (B : Cochains R W) where
  app : ∀ i, V i →ₗ[R] W i
  sq : ∀ i x, B.d i (app i x) = app (i+1) (A.d i x)

namespace Morph
variable (f : Morph A B)

def top (i : ℕ) : A.Coker i →ₗ[R] B.Coker i :=
  Submodule.mapQ _ _ (f.app (i+1)) (by
    rintro _ ⟨u,rfl⟩
    exact ⟨f.app i u,f.sq _ _⟩)

theorem apply_top (i : ℕ) (v : V (i+1)) :
    f.top i (A.cls i v) = B.cls i (f.app (i+1) v) := rfl

def thenMap (g : Morph B C) : Morph A C where
  app i := (g.app i).comp (f.app i)
  sq i v := by rw [comp_apply,comp_apply,g.sq,f.sq]

theorem then_top (g : Morph B C) (i : ℕ) (v : A.Coker i) :
    (f.thenMap g).top i v = g.top i (f.top i v) := by
  obtain ⟨v,rfl⟩ := cls_surj _ v
  rfl

theorem top_surj (i : ℕ) (h : Function.Surjective (f.app (i+1))) :
    Function.Surjective (f.top i) := by
  intro y
  obtain ⟨z,rfl⟩ := cls_surj _ y
  obtain ⟨v,rfl⟩ := h z
  exact ⟨A.cls i v,rfl⟩

end Morph

/-- A short exact sequence of cochain complexes. -/
structure Sequence (A : Cochains R V) (B : Cochains R W) (C : Cochains R U) where
  j : Morph A B
  p : Morph B C
  inj : ∀ i, Function.Injective (j.app i)
  mid : ∀ i, Function.Exact (j.app i) (p.app i)
  onto : ∀ i, Function.Surjective (p.app i)

namespace Sequence
variable (S : Sequence A B C)

theorem zero (i : ℕ) (v : V i) : S.p.app i (S.j.app i v) = 0 :=
  (S.mid i _).mpr ⟨v,rfl⟩

variable (s : ℕ)

/-- A connecting class is represented by a lift whose boundary is
the image of the chosen target representative. -/
def Connect (u : C.Coker s) (v : A.Coker (s+1)) : Prop :=
  ∃ w : W (s+1), ∃ a : V (s+2), C.cls s (S.p.app _ w) = u ∧
    A.cls (s+1) a = v ∧ B.d (s+1) w = S.j.app (s+2) a

theorem single {u v v'} (h : S.Connect s u v) (h' : S.Connect s u v') : v = v' := by
  obtain ⟨w,a,hp,rfl,hw⟩ := h
  obtain ⟨w',a',hp',rfl,hw'⟩ := h'
  obtain ⟨x,hx⟩ := (cls_eq _ _ _).mp (hp.trans hp'.symm)
  obtain ⟨b,rfl⟩ := S.onto _ x
  have hz : S.p.app (s+1) (w - w' - B.d s b) = 0 := by
    rw [map_sub,map_sub,← S.p.sq,hx,sub_self]
  obtain ⟨c,hc⟩ := (S.mid _ _).mp hz
  apply (cls_eq _ _ _).mpr
  refine ⟨c,S.inj _ ?_⟩
  rw [← S.j.sq,hc,map_sub,map_sub,B.dd,sub_zero,hw,hw',map_sub]

end Sequence
end Cochains

end Cumulants

end
end CommutingLifts
