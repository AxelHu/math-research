import CutOverlaps.PlaceSelectMeshLayer
import CutOverlaps.PacketGainSlotsAverage
import CutOverlaps.PacketGainRowTable

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Shield
open DistinctPressure DistinctPressure.PacketGain CollisionSum

variable {M L d : ℕ} {X : Type*} [Fintype X] {μ : X → ℝ} {a : Target φ I M n X}
    {q : Pack A} {W : Plan φ I M}

/-- A guard may depend on a template but its filled slots are independent
of that template and of the target. Further hidden coordinates in R are allowed. -/
structure Layout (W : Plan φ I M) (a : Target φ I M n X) (q : Pack A) (μ : X → ℝ)
    (l L : ℕ) where
  G : Type
  [finite : Fintype G]
  weight : G → ℝ
  nonneg : ∀ g, 0 ≤ weight g
  total : ∑ g, weight g = 1
  key : q.R → G × Word W.S.A l
  target : q.R → X
  law : Factors q.ν key target (fun t => weight t.1 * Line.Iid.weight W.S.ν t.2) μ
  outer : G → List A
  guard : G → Word W.S.A l → List A
  placed : ∀ g, W.S.Placed (guard g)
  spelling : ∀ j, q.word j = outer (key j).1 ++ (a.word (target j) ++ guard (key j).1 (key j).2)
  short : ∀ g x v, (outer g ++ (a.word x ++ guard g v)).length ≤ L*n
  enough : W.b*n ≤ l

attribute [instance] Layout.finite

namespace Layout
variable (s : Layout W a q μ l L)

abbrev Filled := s.G × Word W.S.A l

def mass (g : s.Filled) := s.weight g.1 * Line.Iid.weight W.S.ν g.2

def pattern (g : Row s.G d) : Pattern W.S d l :=
  ⟨s.outer ∘ g, s.guard ∘ g, fun i => s.placed (g i)⟩

def letter (g : s.Filled) (x : X) := s.outer g.1 ++ (a.word x ++ s.guard g.1 g.2)

def product (g : Row s.Filled d) (x : Row X d) :=
  (List.ofFn (fun j => s.letter (g j) (x j))).flatten

theorem word (j : q.R) : q.word j = s.letter (s.key j) (s.target j) := s.spelling j

include s in
theorem bound (j : q.R) : (q.word j).length ≤ L*n := by
  rw [s.spelling]
  exact s.short _ _ _

theorem row (w : Word q.R d) : q.row w = s.product (s.key ∘ w) (s.target ∘ w) := by
  simp only [Pack.row,product,Function.comp_apply,s.word]

theorem size (g : Row s.Filled d) (x : Row X d) : (s.product g x).length ≤ L*n*d := by
  induction d with
  | zero => simp [product]
  | succ d ih =>
    simp only [product,List.ofFn_succ,List.flatten_cons,List.length_append,Nat.mul_succ]
    rw [Nat.add_comm]
    exact Nat.add_le_add (ih (fun i => g i.succ) (fun i => x i.succ)) (s.short _ _ _)

abbrev turn (d : ℕ) := SlotLaw.inRows (Equiv.refl s.Filled) d

theorem samples (g : Row s.G d) (w : W.Choices d l) :
    wordLaw s.mass d (s.turn d (g,w)) = wordLaw s.weight d g * W.mass d l w := by
  change (∏ i, s.weight (g i) * Line.Iid.weight W.S.ν (w i)) = _
  simp only [Finset.prod_mul_distrib,wordLaw,Plan.mass]

theorem pattern_word (g : Row s.G d) (u : Row X d) (w : W.Choices d l) :
    (s.pattern g).product (a.row u) w = s.product (s.turn d (g,w)) u := rfl

end Layout
end Shield

end CutOverlaps.History.Sets
