module
public import CommutingLifts.CumulantsChainHom

/-!
# The connecting map with its image and injectivity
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

namespace Sequence
variable (S : Sequence A B C) (s : ℕ) (hc : C.d (s+1) = 0)

include hc in
theorem exists_connect (u : C.Coker s) : ∃ v, S.Connect s u v := by
  obtain ⟨x,rfl⟩ := cls_surj _ u
  obtain ⟨w,rfl⟩ := S.onto _ x
  have hz : S.p.app _ (B.d (s+1) w) = 0 := by rw [← S.p.sq,hc,LinearMap.zero_apply]
  obtain ⟨a,ha⟩ := (S.mid _ _).mp hz
  exact ⟨_,w,a,rfl,rfl,ha.symm⟩

/-- A connecting map of degree one on the relative cohomology index. -/
def connect (hc : C.d (s+1) = 0) : C.Coker s →ₗ[R] A.Coker (s+1) where
  toFun u := (S.exists_connect s hc u).choose
  map_add' u v := by
    apply S.single _ (S.exists_connect s hc (u+v)).choose_spec
    obtain ⟨w,a,hw,ha,h⟩ := (S.exists_connect s hc u).choose_spec
    obtain ⟨z,b,hz,hb,h'⟩ := (S.exists_connect s hc v).choose_spec
    exact ⟨w+z,a+b,by rw [map_add,map_add,hw,hz],
      by rw [map_add,ha,hb],by rw [map_add,h,h',map_add]⟩
  map_smul' r u := by
    apply S.single _ (S.exists_connect s hc (r • u)).choose_spec
    obtain ⟨w,a,hw,ha,h⟩ := (S.exists_connect s hc u).choose_spec
    exact ⟨r • w,r • a,by rw [map_smul,map_smul,hw],
      by rw [map_smul,ha]; rfl,by rw [map_smul,h,map_smul]⟩

theorem formula (u : C.Coker s) : S.Connect s u (S.connect s hc u) :=
  (S.exists_connect s hc u).choose_spec

theorem inject (hb : B.Below (s+1)) : Function.Injective (S.connect s hc) := by
  rw [← LinearMap.ker_eq_bot]
  apply le_bot_iff.mp
  intro u hu
  have h0 := mem_ker.mp hu
  obtain ⟨w,a,hw,ha,h⟩ := S.formula s hc u
  obtain ⟨v,hv⟩ := (cls_zero _ _).mp (ha.trans h0)
  have hz : B.d (s+1) (w - S.j.app (s+1) v) = 0 := by
    rw [map_sub,S.j.sq,hv,h,sub_self]
  obtain ⟨z,hz⟩ := hb s (Nat.lt_succ_self _) _ hz
  rw [Submodule.mem_bot,← hw,cls_zero]
  refine ⟨S.p.app s z,?_⟩
  rw [S.p.sq,← hz,map_sub,S.zero,sub_zero]

theorem exact : Function.Exact (S.connect s hc) (S.j.top (s+1)) := by
  intro v
  constructor
  · intro hv
    obtain ⟨a,rfl⟩ := cls_surj _ v
    rw [S.j.apply_top,cls_zero] at hv
    obtain ⟨w,hw⟩ := hv
    exact ⟨_,S.single _ (S.formula s hc (C.cls s (S.p.app _ w))) ⟨w,a,rfl,rfl,hw⟩⟩
  · rintro ⟨u,rfl⟩
    obtain ⟨w,a,_,ha,h⟩ := S.formula s hc u
    rw [← ha,S.j.apply_top,cls_zero]
    exact ⟨w,h⟩

theorem onto_top (hz : ∀ u : U (s+2), u = 0) :
    Function.Surjective (S.j.top (s+1)) :=
  S.j.top_surj _ fun w => (S.mid _ w).mp (hz _)

variable
    {V' : ℕ → Type*} [∀ i, AddCommGroup (V' i)] [∀ i, Module R (V' i)]
    {A' : Cochains R V'}
    {W' : ℕ → Type*} [∀ i, AddCommGroup (W' i)] [∀ i, Module R (W' i)]
    {B' : Cochains R W'}
    {U' : ℕ → Type*} [∀ i, AddCommGroup (U' i)] [∀ i, Module R (U' i)]
    {C' : Cochains R U'}

theorem natural (S' : Sequence A' B' C') (hc' : C'.d (s+1) = 0)
    (f : Morph A A') (g : Morph B B') (h : Morph C C')
    (hj : ∀ v, S'.j.app (s+2) (f.app _ v) = g.app _ (S.j.app _ v))
    (hp : ∀ w, S'.p.app (s+1) (g.app _ w) = h.app _ (S.p.app _ w))
    (u : C.Coker s) :
    S'.connect s hc' (h.top s u) = f.top (s+1) (S.connect s hc u) := by
  apply S'.single s (S'.formula s hc' _)
  obtain ⟨w,a,hw,ha,he⟩ := S.formula s hc u
  refine ⟨g.app _ w,f.app _ a,?_,?_,?_⟩
  · rw [hp,← hw,h.apply_top]
  · rw [← ha,f.apply_top]
  · rw [g.sq,he,hj]

end Sequence
end Cochains

end Cumulants

end
end CommutingLifts
