module
public import CommutingLifts.CumulantsCubeBox

/-!
# Face commutation, cancellation of signs and exactness on vertices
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

def side_map (f : B.Family D) (b : Bool) : (B.side b).Family (D.side b) :=
  fun i => f (bit b i)

theorem Compatible.side {f : B.Family D} (h : Compatible f) (b : Bool) :
    Compatible (side_map f b) :=
  fun e x => h (.later b e) x

theorem face (f : B.Family D) (b : Bool) (x : B.All) :
    D.part b (pointwise f x) = pointwise (side_map f b) (B.part b x) := rfl

theorem bridge_square {f : B.Family D} (h : Compatible f) (x : (B.side false).All) :
    pointwise D.bridge (pointwise (side_map f false) x) =
    pointwise (side_map f true) (pointwise B.bridge x) :=
  funext fun u => h (.head u) (x u)

theorem natural {f : X.Family Y} (h : Compatible f) (x : X.All) :
    Y.diff (pointwise f x) = pointwise f (X.diff x) := by
  induction n with
  | zero => rw [diff,diff,LinearMap.zero_apply,LinearMap.zero_apply,map_zero]
  | succ n ih =>
    apply Y.parts
    · rw [Y.bottom,face,ih (h.side false),face,X.bottom]
    · rw [Y.top,face,face,bridge_square h,ih (h.side true),face,X.top,map_sub]

theorem square_zero (h : X.Commutes) (x : X.All) : X.diff (X.diff x) = 0 := by
  induction n with
  | zero => rw [diff,LinearMap.zero_apply]
  | succ n ih =>
    have hl := ih (side_commutes h false) (X.part false x)
    have hr := ih (side_commutes h true) (X.part true x)
    apply X.parts
    · rw [X.bottom,X.bottom,hl,map_zero]
    · rw [X.top,X.bottom,X.top,map_sub,natural (X.bridge_compatible h),hr,sub_zero,
        sub_self,map_zero]

def Vanishes (X : Box K n) : Prop :=
  ∀ {i : Fin n} {x y : Vertex n} (e : Edge i x y) (v : X.V x), X.edge e v = 0

theorem Vanishes.side (h : B.Vanishes) (b : Bool) : (B.side b).Vanishes :=
  fun e v => h (.later b e) v

theorem diff_zero (h : X.Vanishes) (x : X.All) : X.diff x = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    apply X.parts
    · rw [X.bottom,ih (h.side false),map_zero]
    · rw [X.top,ih (h.side true),sub_zero,map_zero]
      exact funext fun u => h (.head u) (x (bit false u))

theorem point_inj {f : X.Family Y} (h : ∀ a, Function.Injective (f a)) :
    Function.Injective (pointwise f) :=
  fun _ _ e => funext fun i => h i (congrFun e i)

theorem point_surj {f : X.Family Y} (h : ∀ a, Function.Surjective (f a)) :
    Function.Surjective (pointwise f) := by
  intro y
  choose x hx using fun i => h i (y i)
  exact ⟨x,funext hx⟩

theorem point_exact {Z : Box K n} {f : X.Family Y} {g : Y.Family Z}
    (h : ∀ a, Function.Exact (f a) (g a)) : Function.Exact (pointwise f) (pointwise g) := by
  intro y
  constructor
  · intro he
    choose x hx using fun i => (h i (y i)).mp (congrFun he i)
    exact ⟨x,funext hx⟩
  · rintro ⟨x,rfl⟩
    exact funext fun i => (h i _).mpr ⟨x i,rfl⟩

end Box
end Cube

end Cumulants

end
end CommutingLifts
