module
public import CommutingLifts.CumulantsCubeVertex

/-!
# A signed cube of modules without a choice of bases
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Cube
open Vertex
open scoped Classical

variable {K : Type*} [CommRing K] {n : ℕ}

structure Box (K : Type*) [CommRing K] (n : ℕ) where
  V : Vertex n → Type*
  [ad : ∀ x, AddCommGroup (V x)]
  [md : ∀ x, Module K (V x)]
  edge : ∀ {i : Fin n} {x y : Vertex n}, Edge i x y → V x →ₗ[K] V y

attribute [instance] Box.ad Box.md

namespace Box
variable {X Y : Box K n}

def Commutes (X : Box K n) : Prop :=
  ∀ {i j : Fin n} {a b c d : Vertex n}
    (u : Edge i a b) (v : Edge j a c) (w : Edge j b d) (z : Edge i c d)
    (x : X.V a), X.edge w (X.edge u x) = X.edge z (X.edge v x)

abbrev All (X : Box K n) := (x : Vertex n) → X.V x
abbrev Family (X Y : Box K n) := ∀ x, X.V x →ₗ[K] Y.V x

def Compatible (f : X.Family Y) : Prop :=
  ∀ {i : Fin n} {x y : Vertex n} (h : Edge i x y) (v : X.V x),
    Y.edge h (f x v) = f y (X.edge h v)

def pointwise (f : X.Family Y) : X.All →ₗ[K] Y.All :=
  LinearMap.pi fun x => (f x).comp (LinearMap.proj x)

def side (B : Box K (n+1)) (b : Bool) : Box K n where
  V x := B.V (bit b x)
  edge h := B.edge (.later b h)

theorem side_commutes {B : Box K (n+1)} (h : B.Commutes) (b : Bool) :
    (B.side b).Commutes :=
  fun u v w z x => h (.later b u) (.later b v) (.later b w) (.later b z) x

variable (B : Box K (n+1))

def bridge : (B.side false).Family (B.side true) := fun x => B.edge (.head x)

theorem bridge_compatible (h : B.Commutes) : Compatible B.bridge :=
  fun u x => h (.head _) (.later false u) (.later true u) (.head _) x

def part (b : Bool) : B.All →ₗ[K] (B.side b).All :=
  LinearMap.pi fun i => LinearMap.proj (bit b i)

def pair (x : (B.side false).All) (y : (B.side true).All) : B.All
  | bit false i => x i
  | bit true i => y i

@[simp] theorem part_pair_false (x : (B.side false).All) (y : (B.side true).All) :
    B.part false (B.pair x y) = x := rfl

@[simp] theorem part_pair_true (x : (B.side false).All) (y : (B.side true).All) :
    B.part true (B.pair x y) = y := rfl

theorem parts {x y : B.All} (hl : B.part false x = B.part false y)
    (hr : B.part true x = B.part true y) : x = y := by
  funext u
  cases u with
  | bit b i =>
    cases b
    · exact congrFun hl i
    · exact congrFun hr i

/-- The signed differential. The minus sign on the upper face
gives one sign change for each earlier bit already set. -/
def diff : ∀ {m : ℕ} (X : Box K m), X.All →ₗ[K] X.All
  | 0, _ => 0
  | n+1, X =>
    { toFun := fun x => X.pair (diff (X.side false) (X.part false x))
        (pointwise X.bridge (X.part false x) - diff (X.side true) (X.part true x))
      map_add' := by
        intro x y
        apply X.parts
        · simp
        · simp only [map_add,part_pair_true]
          abel
      map_smul' := by
        intro r x
        apply X.parts
        · simp
        · simp [smul_sub] }

theorem bottom (x : B.All) :
    B.part false (B.diff x) = (B.side false).diff (B.part false x) := rfl

theorem top (x : B.All) :
    B.part true (B.diff x) =
      pointwise B.bridge (B.part false x) - (B.side true).diff (B.part true x) := rfl

end Box
end Cube

end Cumulants

end
end CommutingLifts
