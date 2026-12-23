import CutOverlaps.PlaceSelectSpliceBatch
import CutOverlaps.PlaceSelectSpliceContradiction
import Mathlib.Probability.ProbabilityMassFunction.Constructions

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Shield
open DistinctPressure DistinctPressure.PacketGain Line

variable {M L : ℕ} {X : Type} [Fintype X]
    {W : Plan φ I M} (a : Target φ I M n X) (Q : Slotted W.S)


structure Box (A : Type*) where
  E : Type
  [finite : Fintype E]
  [live : Nonempty E]
  [space : MeasurableSpace E]
  [atoms : MeasurableSingletonClass E]
  ν : Measure E
  [prob : IsProbabilityMeasure ν]
  outer : E → List A
  bridge : E → List A
  last : List A

attribute [instance] Box.finite Box.live Box.space Box.atoms Box.prob

namespace Box

variable (B : Box A)

def spell (e : B.E) (v : Word Q.q.R m) (x : X) :=
  B.outer e ++ (a.word x ++ (B.bridge e ++ (Q.q.row v ++ B.last)))

def Short (m L : ℕ) : Prop :=
  ∀ e v x, (B.spell a Q e (m := m) v x).length ≤ L*n

def extra (g : B.E × Word Q.T m) := B.ν.real {g.1} * ∏ j, Q.mass (g.2 j)

theorem extra_nonneg (g : B.E × Word Q.T m) : 0 ≤ B.extra Q g :=
  mul_nonneg measureReal_nonneg (Finset.prod_nonneg (fun _ _ => Q.nn _))

theorem extra_total (m : ℕ) : ∑ g : B.E × Word Q.T m, B.extra Q g = 1 := by
  have h := CollisionSum.wordLaw_total Q.total m
  unfold extra
  rw [Fintype.sum_prod_type]
  simp only [← Finset.mul_sum,show ∑ w : Word Q.T m, (∏ j, Q.mass (w j)) = 1 from h,mul_one]
  simp

variable [Nonempty X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (κ : Measure X) [IsProbabilityMeasure κ]

def draw (m : ℕ) : Pack A where
  R := (B.E × Word Q.q.R m) × X
  ν := (B.ν.prod (Q.q.roll m)).prod κ
  word z := B.spell a Q z.1.1 z.1.2 z.2
  positive := by
    intro z
    simp only [spell,List.length_append,a.len]
    have := a.positive
    omega

local notation "T" => B.draw a Q κ m

def target : (T).R → X := Prod.snd

def outside : (T).R → B.E := fun z => z.1.1

def copies : (T).R → Word Q.q.R m := fun z => z.1.2

def key : (T).R → (B.E × Word Q.T m) × Word W.S.A (m*Q.slots) := fun z =>
  ((z.1.1, ((Q.batch m).symm z.1.2).1), ((Q.batch m).symm z.1.2).2)

def guard (g : B.E × Word Q.T m) (w : Word W.S.A (m*Q.slots)) :=
  B.bridge g.1 ++ (Q.q.row (Q.batch m (g.2,w)) ++ B.last)

theorem free (g : B.E × Word Q.T m) : W.S.Placed (B.guard Q g) :=
  ((Q.batch_placed g.2).after B.last).before (B.bridge g.1)

end Box
end Shield

end CutOverlaps.History.Sets
