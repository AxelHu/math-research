module
public import CommutingLifts.PrismArcsPeriod

/-!
# Central representatives and the homology map
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace PrismArcs

open Finset
open scoped Classical

namespace Board

variable {R : Type*} [CommRing R] (p : Board R)

variable (S : Type*) [CommRing S] [Algebra S R]

def firstPair : R →ₗ[S] R × R :=
  (LinearMap.id : R →ₗ[S] R).prod 0

theorem center_cycle (z : R) (hz : z ∈ (p.W S).hi) :
    (z,0) ∈ (p.homology true S).hi := by
  obtain ⟨hx,hy⟩ := (p.W_hi S z).mp hz
  simp [hom_hi,diff,hx,hy]

theorem center_boundary (z : R) (hz : z ∈ (p.W S).lo) :
    (z,0) ∈ (p.homology true S).lo := by
  obtain ⟨a,b,ha,hb,rfl⟩ := (p.W_lo S z).mp hz
  rw [hom_lo]
  refine ⟨(b,-a),?_⟩
  ext <;> simp [diff,V,ha,hb]
  linear_combination hb

def centralMap : (p.W S).Space →ₗ[S] (p.homology true S).Space :=
  (p.W S).lift _ (firstPair S) (p.center_cycle S)
    (fun a _ => p.center_boundary S a)

theorem centralMap_cls (a : (p.W S).hi) :
    p.centralMap S ((p.W S).cls a) =
      (p.homology true S).cls ⟨(a.val,0),p.center_cycle S a a.property⟩ := rfl

def liftA (z : R) : p.Step := ⟨p.A * z,z,0⟩
def liftB (z : R) : p.Step := ⟨p.B * z,0,z⟩
def cup (z : R) : p.up.Step :=
  ⟨⟨p.A * p.B * z,p.B * z,p.A * z⟩,p.liftB z,p.liftA z⟩

theorem cup_center (z : R) (hz : z ∈ (p.W S).hi) :
    p.cup z ∈ (p.up.up.W S).hi := by
  obtain ⟨hx,hy⟩ := (p.W_hi S z).mp hz
  rw [W_hi,ker_X,ker_Y]
  have ha : p.up.x * p.liftA z = 0 := by
    rw [ker_X]
    exact ⟨by unfold liftA U; dsimp only; linear_combination -hx - hy,
      p.killLeft hx,by simp [liftA]⟩
  have hb : p.up.y * p.liftB z = 0 := by
    rw [ker_Y]
    exact ⟨by unfold liftB V; dsimp only; linear_combination -hx - hy,
      p.killRight hy,by simp [liftB]⟩
  refine ⟨⟨?_,?_,ha⟩,⟨?_,?_,hb⟩⟩
  · change _ = p.up.U * p.liftB z
    rw [U,add_mul,add_mul,hb,up_x,up_A,inc_mul]
    ext <;> simp [cup,liftB,hx]
    linear_combination -p.B * hx
  · change p.up.v * p.liftB z = 0
    unfold v
    linear_combination (p.up.y + p.up.B) * hb
  · change _ = p.up.V * p.liftA z
    rw [V,add_mul,add_mul,ha,up_y,up_B,inc_mul]
    ext <;> simp [cup,liftA,hy]
    linear_combination -p.A * hy
  · change p.up.u * p.liftA z = 0
    unfold u
    linear_combination (p.up.x + p.up.A) * ha

theorem cup_reduce (z : R) :
    p.reducePair false S (p.up.reducePair true S (p.cup z,0)) = (z,0) := by
  rw [reduce_center]
  simp [cup,liftA,liftB,reducePair,block,parts,colX,colY]


def twice : (p.up.up.homology true S).Space ≃ₗ[S] (p.homology true S).Space :=
  (p.up.period true S).trans (p.period false S)

theorem twice_cup (z : (p.W S).hi) :
    p.twice S (p.up.up.centralMap S
      ((p.up.up.W S).cls ⟨p.cup z,p.cup_center S z z.property⟩)) =
    p.centralMap S ((p.W S).cls z) := by
  rw [centralMap_cls,centralMap_cls,twice,LinearEquiv.trans_apply,period_apply]
  erw [period_apply]
  apply congrArg (p.homology true S).cls
  exact Subtype.ext (p.cup_reduce S z)

theorem central_advance (h : Function.Surjective (p.centralMap S)) :
    Function.Surjective (p.up.up.centralMap S) := by
  intro z
  obtain ⟨w,hw⟩ := h (p.twice S z)
  obtain ⟨a,rfl⟩ := (p.W S).onto w
  refine ⟨(p.up.up.W S).cls ⟨p.cup a,p.cup_center S a a.property⟩,?_⟩
  apply (p.twice S).injective
  rw [twice_cup,hw]

end Board

end PrismArcs

end
end CommutingLifts
