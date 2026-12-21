import CutOverlaps.ProductSpan
import Mathlib.Topology.ContinuousMap.Compact

/-! The metric used for contractions of a compact domain is the
actual supremum metric. Composition is nonexpansive in each factor.
The one-letter inverse estimate is needed only for cancelling
common prefixes. -/

noncomputable section
namespace CutOverlaps.Components

structure Action (X : Type*) [MetricSpace X] where
  map : C(X,X)
  contracts : ∀ x y, dist (map x) (map y) ≤ dist x y

namespace Action

variable {X : Type*} [MetricSpace X]

theorem map_injective : Function.Injective (map (X := X)) := by
  rintro ⟨x,h⟩ ⟨y,g⟩ e
  change x = y at e
  subst y
  rfl

def compose (f g : Action X) : Action X where
  map := f.map.comp g.map
  contracts x y := (f.contracts _ _).trans (g.contracts x y)

instance : Monoid (Action X) where
  one := ⟨ContinuousMap.id X,fun _ _ => le_rfl⟩
  mul := compose
  one_mul f := rfl
  mul_one f := rfl
  mul_assoc _ _ _ := rfl

theorem product_apply (f g : Action X) (x : X) :
    (f*g).map x = f.map (g.map x) := rfl

variable [CompactSpace X]

instance : MetricSpace (Action X) :=
  MetricSpace.induced map map_injective inferInstance

theorem sup_le {f g : Action X} {a : ℝ} (ha : 0 ≤ a) :
    dist f g ≤ a ↔ ∀ x, dist (f.map x) (g.map x) ≤ a :=
  ContinuousMap.dist_le ha

theorem at_le (f g : Action X) (x : X) : dist (f.map x) (g.map x) ≤ dist f g :=
  ContinuousMap.dist_apply_le_dist x

theorem compatible (X : Type*) [MetricSpace X] [CompactSpace X] : Compatible (Action X) := by
  intro f g a b
  apply (sup_le (add_nonneg dist_nonneg dist_nonneg)).mpr
  intro x
  rw [product_apply,product_apply]
  exact (dist_triangle _ (g.map (a.map x)) _).trans
    (add_le_add (at_le f g _) ((g.contracts _ _).trans (at_le a b x)))

theorem cancel {f : Action X} {C : ℝ} (hc : 0 ≤ C)
    (lower : ∀ x y, dist x y ≤ C * dist (f.map x) (f.map y)) (g h : Action X) :
    dist g h ≤ C * dist (f*g) (f*h) := by
  apply (sup_le (mul_nonneg hc dist_nonneg)).mpr
  intro x
  exact (lower _ _).trans (mul_le_mul_of_nonneg_left (at_le (f*g) (f*h) x) hc)

end Action
end CutOverlaps.Components
