import AnalyticOverlaps.LimitInterleave
import Mathlib.Topology.ContinuousMap.Compact

/-! The concrete metric model. Products are actual continuous maps
of a compact metric space with the uniform metric. The entropic part
uses only non-expansion of the letters. -/

noncomputable section
namespace AnalyticOverlaps.Limit
open AnalyticOverlaps.Slot Finset Filter
open scoped Classical Topology

variable {Λ I : Type} [MetricSpace I]

/-- Composition from the outside in, as used in the row experiment. -/
def mapWord (f : Λ → C(I,I)) : (n : ℕ) → Row Λ n → C(I,I)
  | 0, _ => ContinuousMap.id I
  | n+1, w => (mapWord f n (fun i => w i.castSucc)).comp (f (w (Fin.last n)))

abbrev Products (f : Λ → C(I,I)) (n : ℕ) := ↥(Set.range (mapWord f n))

def value (f : Λ → C(I,I)) (n : ℕ) : Row Λ n → Products f n :=
  Set.rangeFactorization (mapWord f n)

lemma value_onto (f : Λ → C(I,I)) (n : ℕ) : Function.Surjective (value f n) :=
  Set.rangeFactorization_surjective

lemma mapWord_split (f : Λ → C(I,I)) (m n : ℕ) (w : Row Λ (m+n)) :
    mapWord f (m+n) w = (mapWord f m (splitWord Λ m n w).1).comp
      (mapWord f n (splitWord Λ m n w).2) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change mapWord f (m+n+1) w = _
    rw [mapWord, ih]
    rfl

variable {f : Λ → C(I,I)}

def Nonexpanding (f : Λ → C(I,I)) : Prop :=
  ∀ i x y, dist (f i x) (f i y) ≤ dist x y

lemma Nonexpanding.word (h : Nonexpanding f) (n : ℕ) (w : Row Λ n) (x y : I) :
    dist (mapWord f n w x) (mapWord f n w y) ≤ dist x y := by
  induction n generalizing x y with
  | zero => exact le_rfl
  | succ n ih =>
    rw [mapWord, ContinuousMap.comp_apply, ContinuousMap.comp_apply]
    exact (ih _ _ _).trans (h _ _ _)

variable [CompactSpace I]

lemma Nonexpanding.twoPieces (h : Nonexpanding f) : TwoPieces (value f) := by
  intro m n w v
  simp only [Subtype.dist_eq, value, Set.rangeFactorization_coe]
  rw [mapWord_split f m n w, mapWord_split f m n v]
  apply (ContinuousMap.dist_le (add_nonneg dist_nonneg dist_nonneg)).mpr
  intro x
  let a := (splitWord Λ m n w).1
  let b := (splitWord Λ m n v).1
  let u := (splitWord Λ m n w).2
  let t := (splitWord Λ m n v).2
  refine (dist_triangle _ (mapWord f m b (mapWord f n u x)) _).trans ?_
  exact add_le_add (ContinuousMap.dist_apply_le_dist (f := mapWord f m a)
    (g := mapWord f m b) (mapWord f n u x))
    ((h.word m b _ _).trans (ContinuousMap.dist_apply_le_dist (f := mapWord f n u)
      (g := mapWord f n t) x))

end AnalyticOverlaps.Limit
