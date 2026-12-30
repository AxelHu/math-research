module
public import CommutingLifts.CommutingLeavesSecond
public import CommutingLifts.CommutingLeavesSummand

/-!
# A split summand in second homology over the dual numbers
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace CommutingLeaves

open Finset
open scoped Classical

/-- The current Lie ring for ℤ[ε]/ε², in its two coordinates. -/
@[ext] structure Tangent (L : Type*) where
  body : L
  diff : L

variable {L : Type*} [LieRing L]

namespace Tangent

def equiv : Tangent L ≃ L × L where
  toFun u := (u.body,u.diff)
  invFun u := ⟨u.1,u.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : AddCommGroup (Tangent L) := equiv.addCommGroup

instance : Bracket (Tangent L) (Tangent L) where
  bracket u v := ⟨⁅u.body,v.body⁆, ⁅u.diff,v.body⁆ + ⁅u.body,v.diff⁆⟩

@[simp] lemma add_mk (u v : Tangent L) :
    u+v = ⟨u.body+v.body,u.diff+v.diff⟩ := rfl

@[simp] lemma lie_mk (u v : Tangent L) :
    ⁅u,v⁆ = ⟨⁅u.body,v.body⁆, ⁅u.diff,v.body⁆ + ⁅u.body,v.diff⁆⟩ := rfl

instance : LieRing (Tangent L) where
  add_lie _ _ _ := by simp [add_lie]; abel
  lie_add _ _ _ := by simp [lie_add]; abel
  lie_self x := by
    apply Tangent.ext
    · exact lie_self _
    · change ⁅x.diff,x.body⁆ + ⁅x.body,x.diff⁆ = 0
      rw [← lie_skew x.diff x.body, neg_add_cancel]
  leibniz_lie u v w := by
    apply Tangent.ext
    · exact leibniz_lie _ _ _
    · simp [lie_add, add_lie]
      abel

def scalar : L →ₗ[ℤ] Tangent L where
  toFun x := ⟨x,0⟩
  map_add' _ _ := by simp
  map_smul' n x := by
    change (⟨n • x,0⟩ : Tangent L) = ⟨n • x,n • (0 : L)⟩
    rw [smul_zero]

def eps : L →ₗ[ℤ] Tangent L where
  toFun x := ⟨0,x⟩
  map_add' _ _ := by simp
  map_smul' n x := by
    change (⟨0,n • x⟩ : Tangent L) = ⟨n • (0 : L),n • x⟩
    rw [smul_zero]

lemma eps_scalar (x y : L) : ⁅eps x,scalar y⁆ = eps ⁅x,y⁆ := by
  change (⟨⁅(0 : L),y⁆, ⁅x,y⁆ + ⁅(0 : L),0⁆⟩ : Tangent L) = ⟨0, ⁅x,y⁆⟩
  simp

lemma scalar_scalar (x y : L) : ⁅scalar x,scalar y⁆ = scalar ⁅x,y⁆ := by
  change (⟨⁅x,y⁆, ⁅(0 : L),y⁆ + ⁅x,0⁆⟩ : Tangent L) = ⟨⁅x,y⁆, 0⟩
  simp

def singleMap (L : Type*) [LieRing L] : Ordered L →ₗ[ℤ] ExteriorQ (Tangent L) :=
  fromOrdered (LinearMap.mk₂ ℤ (fun x y : L => exteriorMap (Tangent L) (eps x) (scalar y))
    (by intros; simp only [map_add, LinearMap.add_apply]) (by intros; simp)
    (by intros; simp only [map_add]) (by intros; simp)) (by
      intro x y z
      have h := wedge_jacobi (eps x) (scalar y) (scalar z)
      rw [eps_scalar, scalar_scalar, ← lie_skew (scalar z) (eps x), eps_scalar,
        wedge_neg, skew (eps x)] at h
      change wedge (eps ⁅x,y⁆) (scalar z) - wedge (eps ⁅x,z⁆) (scalar y) -
        wedge (eps x) (scalar ⁅y,z⁆) = 0
      rw [← h]
      abel)

theorem singleMap_slot (x y : L) :
    singleMap L (slot x y) = wedge (eps x) (scalar y) := rfl

def forget (L : Type*) [LieRing L] : ExteriorQ (Tangent L) →ₗ[ℤ] Ordered L :=
  fromExterior (LinearMap.mk₂ ℤ (fun u v : Tangent L =>
      slotMap L u.diff v.body - slotMap L v.diff u.body)
    (by intros; simp only [add_mk, map_add, LinearMap.add_apply]; abel)
    (by intro n u v
        change slotMap L (n • u.diff) v.body - slotMap L v.diff (n • u.body) = _
        rw [map_smul, LinearMap.smul_apply, map_smul, smul_sub])
    (by intros; simp only [add_mk, map_add, LinearMap.add_apply]; abel)
    (by intro n u v
        change slotMap L u.diff (n • v.body) - slotMap L (n • v.diff) u.body = _
        rw [map_smul, map_smul, LinearMap.smul_apply, smul_sub]))
    (by intro u; exact sub_self _) (by
      intro u v w
      simp only [LinearMap.mk₂_apply, lie_mk, map_add, LinearMap.add_apply]
      simp only [slotMap_apply]
      rw [← lie_skew u.body v.diff, ← lie_skew v.body w.diff, ← lie_skew w.body u.diff]
      simp only [slot_neg]
      have h₁ := boundary u.diff v.body w.body
      have h₂ := boundary v.diff w.body u.body
      have h₃ := boundary w.diff u.body v.body
      rw [← sub_eq_zero.mp h₁, ← sub_eq_zero.mp h₂, ← sub_eq_zero.mp h₃]
      abel)

theorem forget_wedge (u v : Tangent L) :
    forget L (wedge u v) = slot u.diff v.body - slot v.diff u.body := rfl


lemma forget_single (v : Ordered L) : forget L (singleMap L v) = v := by
  obtain ⟨t,rfl⟩ := (boundaries L).mkQ_surjective v
  induction t using TensorProduct.inductionOn with
  | tmul x y =>
    change forget L (singleMap L (slot x y)) = _
    rw [singleMap_slot, forget_wedge]
    change slot x y - slot (0 : L) 0 = slot x y
    simp [slot]
  | add a b ha hb =>
    rw [map_add, map_add, map_add, ha, hb]

lemma forget_boundary (v : ExteriorQ (Tangent L)) :
    bracket L (forget L v) = (secondBracket _ v).diff := by
  obtain ⟨t,rfl⟩ := (secondRelations (Tangent L)).mkQ_surjective v
  induction t using TensorProduct.inductionOn with
  | tmul u v =>
    change bracket L (forget L (wedge u v)) = (secondBracket _ (wedge u v)).diff
    rw [forget_wedge, secondBracket_wedge, map_sub, bracket_slot, bracket_slot,
      sub_eq_add_neg, lie_skew u.body v.diff]
    rfl
  | add a b ha hb =>
    rw [map_add, map_add, map_add, map_add, ha, hb]
    rfl

lemma single_boundary (v : Ordered L) :
    secondBracket _ (singleMap L v) = eps (bracket L v) := by
  obtain ⟨t,rfl⟩ := (boundaries L).mkQ_surjective v
  induction t using TensorProduct.inductionOn with
  | tmul x y =>
    change secondBracket _ (singleMap L (slot x y)) = eps (bracket _ (slot x y))
    rw [singleMap_slot, secondBracket_wedge, eps_scalar, bracket_slot]
  | add a b ha hb =>
    rw [map_add, map_add, map_add, map_add, map_add, ha, hb]

def injectH (L : Type*) [LieRing L] : HOne L →ₗ[ℤ] HTwo (Tangent L) :=
  ((singleMap L).comp (HOne L).subtype).codRestrict _ (by
    intro v
    change secondBracket _ (singleMap L v.val) = 0
    rw [single_boundary, show bracket _ v.val = 0 from v.property, map_zero])

def retractH (L : Type*) [LieRing L] : HTwo (Tangent L) →ₗ[ℤ] HOne L :=
  ((forget L).comp (HTwo (Tangent L)).subtype).codRestrict _ (by
    intro v
    change bracket _ (forget L v.val) = 0
    rw [forget_boundary, show secondBracket _ v.val = 0 from v.property]
    rfl)

theorem splitH (L : Type*) [LieRing L] :
    (retractH L).comp (injectH L) = LinearMap.id := by
  apply LinearMap.ext
  intro v
  exact Subtype.ext (forget_single v.val)

theorem all_primes_current {p : ℕ} (hp : p.Prime) :
    ∃ (i : Stream p →ₗ[ℤ] HTwo (Tangent Hub)) (r : HTwo (Tangent Hub) →ₗ[ℤ] Stream p),
      r.comp i = LinearMap.id := by
  refine ⟨(injectH _).comp (cycles.comp (embed hp)),
    ((project hp).comp readCycles).comp (retractH _), ?_⟩
  rw [LinearMap.comp_assoc, ← LinearMap.comp_assoc (cycles.comp (embed hp)), splitH,
    LinearMap.id_comp, all_primes_adjoint]

end Tangent

end CommutingLeaves

end
end CommutingLifts
