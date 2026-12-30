module
public import CommutingLifts.CumulantsBoxPair

/-!
# Relative polynomial duality for the given free resolution
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Cochains
open Coordinate Coordinate.PowerBox LinearMap
open scoped Classical

variable {s N : ℕ} {K : Type*} [CommRing K]
    {V : ℕ → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module (Pol K s) (V i)]
    [∀ i, Module K (V i)] [∀ i, IsScalarTower K (Pol K s) (V i)]
    {C : Cochains (Pol K s) V}

namespace Resolution
variable [∀ j, Module.Projective (Pol K s) (V j)] (H : C.Resolution (powers N K s))

/-- The dual presentation map. Its scalar law for the variables is
the transpose one, given in pair_action. -/
def dualMap : Covector (Pol K s) V 0 →ₗ[K] Module.Dual K (C.Coker s) where
  toFun := H.pair
  map_add' a b := by
    have he := H.pair_sub (a+b) b
    rw [add_sub_cancel_right] at he
    exact (eq_sub_iff_add_eq.mp he).symm
  map_smul' x a := by
    apply LinearMap.ext
    intro v
    have he := H.pair_action a (algebraMap K (Pol K s) x) v
    rw [IsScalarTower.algebraMap_smul,IsScalarTower.algebraMap_smul,map_smul] at he
    exact he

theorem dual_kernel (a : Covector (Pol K s) V 0) :
    H.dualMap a = 0 ↔ ∃ g : Covector (Pol K s) V 1, g.comp (C.d 1) = a := by
  obtain ⟨b,hb⟩ := H.path_from a le_rfl
  rw [H.path_zero hb]
  constructor
  · intro he v
    rw [← H.read_pair hb]
    exact LinearMap.congr_fun he _
  · intro he
    apply LinearMap.ext
    intro v
    obtain ⟨v,rfl⟩ := cls_surj _ v
    exact (H.read_pair hb v).trans (he v)

theorem dual_surjective : Function.Surjective H.dualMap := by
  intro f
  let g := f.comp ((C.cls s).restrictScalars K)
  have hk (j : Fin s) (v : V (s+1)) : g ((MvPolynomial.X j ^ (N+1) : Pol K s) • v) = 0 := by
    obtain ⟨u,hu⟩ := H.kill j.val j.isLt v
    simp only [powers,coords,dite_eq_left j.isLt] at hu
    have he : C.cls s (C.d s u) = 0 := (cls_zero _ _).mpr ⟨u,rfl⟩
    change f (C.cls s _) = 0
    rw [← hu,he,map_zero]
  obtain ⟨b,hb⟩ := trace_lift N g hk
  have hc : (powers N K s).Closed C s s b := by
    apply (trace_zero N (b.comp (C.d s))).mp
    intro v
    have he : C.cls s (C.d s v) = 0 := (cls_zero _ _).mpr ⟨v,rfl⟩
    rw [comp_apply,hb]
    change f (C.cls s (C.d s v)) = 0
    rw [he,map_zero]
  obtain ⟨a,ha⟩ := Parameters.path_to le_rfl hc
  refine ⟨a,LinearMap.ext fun v => ?_⟩
  obtain ⟨v,rfl⟩ := cls_surj _ v
  exact (H.read_pair ha v).trans (hb v)

variable {W : ℕ → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module (Pol K s) (W i)]
    [∀ i, Module K (W i)] [∀ i, IsScalarTower K (Pol K s) (W i)]
    [∀ j, Module.Projective (Pol K s) (W j)] {B : Cochains (Pol K s) W}

theorem dual_natural (G : B.Resolution (powers N K s)) (f : Morph B C)
    (a : Covector (Pol K s) V 0) (v : B.Coker s) :
    G.dualMap (a.comp (f.app 1)) v = H.dualMap a (f.top s v) := by
  obtain ⟨b,hb⟩ := H.path_from a le_rfl
  obtain ⟨v,rfl⟩ := cls_surj _ v
  rw [f.apply_top]
  exact (G.read_pair (hb.pull f) v).trans (H.read_pair hb _).symm

end Resolution
end Cochains

end Cumulants

end
end CommutingLifts
