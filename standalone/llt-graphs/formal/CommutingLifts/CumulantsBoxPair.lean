module
public import CommutingLifts.CumulantsBoxLift

/-!
# The pairing on the full top cokernel with its variable action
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

/-- Read a closed last functional as a functional on the actual top cokernel. -/
def traceForm (b : Covector (Pol K s) V s) (hb : (powers N K s).Closed C s s b) :
    Module.Dual K (C.Coker s) :=
  ((C.d s).range.restrictScalars K).liftQ
    ((MvPolynomial.lcoeff K (corner N s)).comp (b.restrictScalars K)) (by
      rintro _ ⟨v,rfl⟩
      exact extreme N (hb v))

theorem read_trace {b : Covector (Pol K s) V s} (hb : (powers N K s).Closed C s s b)
    (v : V (s+1)) :
    traceForm b hb (C.cls s v) = (b v).coeff (corner N s) := rfl

namespace Resolution
variable [∀ j, Module.Projective (Pol K s) (V j)] (H : C.Resolution (powers N K s))

include H

omit [∀ i, Module K (V i)] [∀ i, IsScalarTower K (Pol K s) (V i)] in
theorem path_zero {a : Covector (Pol K s) V 0} {b : Covector (Pol K s) V s}
    (h : (powers N K s).Path C a s b) :
    (∃ g : Covector (Pol K s) V 1, g.comp (C.d 1) = a) ↔
      ∀ v, (b v).coeff (corner N s) = 0 := by
  rw [H.path_kernel h,trace_zero]
  rfl

omit [∀ i, Module K (V i)] [∀ i, IsScalarTower K (Pol K s) (V i)] in
theorem unique_trace {a : Covector (Pol K s) V 0} {b b' : Covector (Pol K s) V s}
    (h : (powers N K s).Path C a s b) (h' : (powers N K s).Path C a s b') (v : V (s+1)) :
    (b v).coeff (corner N s) = (b' v).coeff (corner N s) := by
  have he := (H.path_zero (h.sub h')).mp ⟨0,by rw [sub_self]; rfl⟩ v
  rwa [LinearMap.sub_apply,AddMonoidAlgebra.coeff_sub,_root_.sub_apply,sub_eq_zero] at he

omit H in
def pair (H : C.Resolution (powers N K s)) (a : Covector (Pol K s) V 0) :
    Module.Dual K (C.Coker s) :=
  traceForm _ ((H.path_from a le_rfl).choose_spec.closed le_rfl)

theorem read_pair {a : Covector (Pol K s) V 0} {b : Covector (Pol K s) V s}
    (h : (powers N K s).Path C a s b) (v) :
    H.pair a (C.cls s v) = (b v).coeff (corner N s) :=
  H.unique_trace (H.path_from a le_rfl).choose_spec h v

theorem pair_sub (a b : Covector (Pol K s) V 0) :
    H.pair (a-b) = H.pair a - H.pair b := by
  obtain ⟨x,hx⟩ := H.path_from a le_rfl
  obtain ⟨y,hy⟩ := H.path_from b le_rfl
  apply LinearMap.ext
  intro v
  obtain ⟨v,rfl⟩ := cls_surj _ v
  rw [H.read_pair (hx.sub hy),LinearMap.sub_apply,LinearMap.sub_apply,
    H.read_pair hx,H.read_pair hy,AddMonoidAlgebra.coeff_sub,_root_.sub_apply]

theorem pair_action (a : Covector (Pol K s) V 0) (r : Pol K s) (v : C.Coker s) :
    H.pair (r • a) v = H.pair a (r • v) := by
  obtain ⟨x,hx⟩ := H.path_from a le_rfl
  obtain ⟨v,rfl⟩ := cls_surj _ v
  rw [← map_smul,H.read_pair (hx.smul r),H.read_pair hx,LinearMap.smul_apply,map_smul]

end Resolution
end Cochains

end Cumulants

end
end CommutingLifts
