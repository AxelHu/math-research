module
public import CommutingLifts.CommutingLeavesPresented

/-!
# The coadjoint extension over an arbitrary abelian target
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace CommutingLeaves

open Finset
open scoped Classical

variable {M T : Type*} [LieRing M] [AddCommGroup T]

@[ext] structure Double (M T : Type*) [LieRing M] [AddCommGroup T] where
  base : M
  cost : M →+ T

namespace Double

def equiv : Double M T ≃ M × (M →+ T) where
  toFun u := (u.base, u.cost)
  invFun u := ⟨u.1, u.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : AddCommGroup (Double M T) := equiv.addCommGroup

def coact (x : M) (f : M →+ T) : M →+ T :=
  AddMonoidHom.mk' (fun y => -f ⁅x,y⁆) (by intros; rw [lie_add, map_add, neg_add])

@[simp] theorem coact_apply (x y : M) (f : M →+ T) :
    coact x f y = -f ⁅x,y⁆ := rfl

instance : Bracket (Double M T) (Double M T) where
  bracket u v := ⟨⁅u.base,v.base⁆, coact u.base v.cost - coact v.base u.cost⟩

@[simp] lemma add_mk (u v : Double M T) :
    u + v = ⟨u.base + v.base, u.cost + v.cost⟩ := rfl

@[simp] lemma zero_mk : (0 : Double M T) = ⟨0,0⟩ := rfl

@[simp] lemma lie_mk (u v : Double M T) :
    ⁅u,v⁆ = ⟨⁅u.base,v.base⁆, coact u.base v.cost - coact v.base u.cost⟩ := rfl

instance : LieRing (Double M T) where
  add_lie u v w := by
    apply Double.ext
    · simp [add_lie]
    · ext x; simp [add_lie]; abel
  lie_add u v w := by
    apply Double.ext
    · simp [lie_add]
    · ext x; simp [add_lie]; abel
  lie_self _ := by simp
  leibniz_lie u v w := by
    apply Double.ext
    · exact leibniz_lie u.base v.base w.base
    · ext x
      simp
      abel

def baseIn (x : M) : Double M T := ⟨x,0⟩
def costIn (f : M →+ T) : Double M T := ⟨0,f⟩

theorem commute_cost (x : M) (f : M →+ T) (h : ∀ y, f ⁅x,y⁆ = 0) :
    ⁅baseIn (T := T) x,costIn f⁆ = 0 := by
  apply Double.ext
  · simp [baseIn, costIn]
  · ext u; simp [baseIn, costIn, h]

theorem base_bracket (x y : M) :
    ⁅baseIn (T := T) x,baseIn (T := T) y⁆ = (baseIn ⁅x,y⁆ : Double M T) := by
  apply Double.ext
  · rfl
  · ext z; simp [baseIn]

def ordered : Double M T →ₗ[ℤ] Double M T →ₗ[ℤ] T :=
  LinearMap.mk₂ ℤ (fun u v => v.cost u.base)
    (by intros; simp) (by intro k u v; exact map_zsmul v.cost k u.base)
    (by intros; simp) (by intros; rfl)

@[simp] lemma ordered_apply (u v : Double M T) : ordered u v = v.cost u.base := rfl

theorem adjoint (u v w : Double M T) :
    ordered ⁅u,v⁆ w - ordered ⁅u,w⁆ v - ordered u ⁅v,w⁆ = 0 := by
  simp only [ordered_apply, lie_mk, AddMonoidHom.sub_apply, coact_apply]
  rw [← lie_skew u.base v.base, ← lie_skew u.base w.base]
  simp only [map_neg]
  abel

def eval : Double M T →ₗ[ℤ] Double M T →ₗ[ℤ] T := ordered + ordered.flip

lemma eval_apply (u v : Double M T) : eval u v = v.cost u.base + u.cost v.base := rfl

lemma symm (u v : Double M T) : eval u v = eval v u := add_comm _ _

lemma inv (u v w : Double M T) : eval ⁅u,v⁆ w = eval u ⁅v,w⁆ := by
  simp only [eval_apply, lie_mk, AddMonoidHom.sub_apply, coact_apply]
  rw [← lie_skew u.base v.base, ← lie_skew u.base w.base]
  simp only [map_neg]
  abel

end Double

end CommutingLeaves

end
end CommutingLifts
