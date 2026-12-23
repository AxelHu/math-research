import CutOverlaps.PacketGainGuardCopy

/-! Coupling the two independent matchings. The enlarged space
only encodes witnessed arrows. The weights used for its loss
are those of the original conditioned law. -/

noncomputable section
open AnalyticOverlaps.Guard Finset
open scoped Classical
namespace DistinctPressure.PacketGain.Guarding

variable {I U : Type} {E : I → Prop} {p q : I → I} {v : U} {sym : I → U}

structure Pairs (E : I → Prop) (sym : I → U) (p q : I → I) (v : U) where
  past : U → PartialEquiv (I × U) (I × U)
  future : U → PartialEquiv (I × U) (I × U)
  left : ∀ u, Full (liftKey p) (token E v) (slot E sym u) (past u)
  right : ∀ u, Full (liftKey q) (token E v) (slot E sym u) (future u)

theorem pairs [Fintype I] [Nonempty I] [Fintype U] [Nonempty U]
    (E : I → Prop) (sym : I → U) (p q : I → I) (v : U) :
    Nonempty (Pairs E sym p q v) := by
  choose a ha using fun u => choose_full (liftKey p) (token E v) (slot E sym u)
  choose b hb using fun u => choose_full (liftKey q) (token E v) (slot E sym u)
  exact ⟨a,b,ha,hb⟩

namespace Pairs
variable (m : Pairs E sym p q v)

def arrows (u : U) := (m.future u).trans (m.past u).symm

def live (i : I × U) :=
  i ∈ (m.past (sym i.1)).target ∧ i ∈ (m.future (sym i.1)).target

def input : Cut (I × U) :=
  ⟨fun i => (m.past (sym i.1)).symm i,id⟩

def output : Cut (I × U) :=
  ⟨id,fun i => (m.future (sym i.1)).symm i⟩

theorem witness {i : I × U} (hi : m.live i) :
    E i.1 ∧ p (m.input.label i).1 = p i.1 ∧ q (m.output.label i).1 = q i.1 := by
  have a := (m.left (sym i.1)).flip.valid i hi.1
  have b := (m.right (sym i.1)).flip.valid i hi.2
  exact ⟨a.1.1,a.2.2,b.2.2⟩

variable [Fintype I] [DecidableEq I] [Fintype U] [DecidableEq U]

def arrowsOnly : Transition (fun _ => 0) m.live m.input m.output U where
  symbol := sym ∘ Prod.fst
  q := fun _ => 1
  pos := fun _ => zero_lt_one
  independent := by simp [joint,aggregate]
  reveal := ⟨fun i => (sym i.1,m.input.past i),fun _ => rfl⟩
  pred := fun u => m.arrows u
  back := by
    intro i hi
    change (m.past (sym i.1)).symm ((m.future (sym i.1))
      ((m.future (sym i.1)).symm i)) = (m.past (sym i.1)).symm i
    rw [PartialEquiv.right_inv _ hi.2]

theorem supported : m.arrowsOnly.Supported m.arrows := by
  intro u y hy
  let z := m.future u y
  have hz : sym z.1 = u := ((m.right u).valid y hy.1).2.1.2
  have ok : m.live z := by
    unfold live
    rw [hz]
    exact ⟨hy.2,(m.future u).map_source hy.1⟩
  refine ⟨z,ok,hz,?_,?_⟩
  · change (m.future (sym z.1)).symm z = y
    rw [hz]
    exact (m.future u).left_inv hy.1
  · change (m.past (sym z.1)).symm z = (m.past u).symm z
    rw [hz]

end Pairs

end DistinctPressure.PacketGain.Guarding
