import CutOverlaps.PlaceSelectSpliceSlotted

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Shield
open DistinctPressure DistinctPressure.PacketGain CollisionSum

variable {M L d : ℕ} {X : Type} [Fintype X] {μ : X → ℝ} {a : Target φ I M n X}
    {q : Pack A} {W : Plan φ I M}

namespace Layout

variable (s : Layout W a q μ l L)

def index (j : q.R) := (((s.key j).1,s.target j),(s.key j).2)

def Complete : Prop := Function.Bijective s.index

def rebuild (h : s.Complete) := (Equiv.ofBijective s.index h).symm

theorem rebuild_index (h : s.Complete) (g : s.G) (x : X) (w : Word W.S.A l) :
    s.index (s.rebuild h ((g,x),w)) = ((g,x),w) :=
  (Equiv.ofBijective s.index h).apply_symm_apply _

theorem key_rebuild (h : s.Complete) (g : s.G) (x : X) (w : Word W.S.A l) :
    s.key (s.rebuild h ((g,x),w)) = (g,w) :=
  congrArg (fun z => (z.1.1,z.2)) (s.rebuild_index h g x w)

theorem target_rebuild (h : s.Complete) (g : s.G) (x : X) (w : Word W.S.A l) :
    s.target (s.rebuild h ((g,x),w)) = x :=
  congrArg (fun z => z.1.2) (s.rebuild_index h g x w)

theorem rebuilt_law (h : s.Complete) (g : s.G) (x : X) (w : Word W.S.A l) :
    q.ν.real {s.rebuild h ((g,x),w)} = (s.weight g * μ x) * Line.Iid.weight W.S.ν w := by
  have pre : {j | s.key j = (g,w) ∧ s.target j = x} =
      {s.rebuild h ((g,x),w)} := by
    ext j
    refine ⟨fun e => ?_,?_⟩
    · apply h.1
      rw [s.rebuild_index]
      simp only [index,e.1,e.2]
    rintro (rfl : j = s.rebuild h ((g,x),w))
    exact ⟨s.key_rebuild h g x w,s.target_rebuild h g x w⟩
  have step := s.law (g,w) x
  rw [pre] at step
  exact step.trans (by ring)

theorem kept (h : s.Complete) (g : s.G) (x : X) :
    W.S.Placed (fun w => q.word (s.rebuild h ((g,x),w))) := by
  simp only [s.spelling,s.key_rebuild,s.target_rebuild]
  exact ((s.placed g).before (a.word x)).before (s.outer g)

def renew (h : s.Complete) (pos : ∀ x, 0 < μ x) (total : ∑ x, μ x = 1) (slots : 0 < l) :
    Slotted W.S where
  q := q
  slots := l
  pos := slots
  T := s.G × X
  mass := fun z => s.weight z.1 * μ z.2
  nn := fun z => mul_nonneg (s.nonneg _) (pos _).le
  total := by rw [Fintype.sum_prod_type]; simp only [←Finset.mul_sum,total,mul_one,s.total]
  build := s.rebuild h
  weight := fun t w => s.rebuilt_law h t.1 t.2 w
  placed := fun t => s.kept h t.1 t.2

end Layout
end Shield

end CutOverlaps.History.Sets
