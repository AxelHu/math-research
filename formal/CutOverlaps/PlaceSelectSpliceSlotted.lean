import CutOverlaps.PlaceSelectSpliceLaw
import DistinctPressure.DefectInfimum

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Shield
open DistinctPressure DistinctPressure.PacketGain Defect Line

variable {S : Deck A}


structure Slotted (S : Deck A) where
  q : Pack A
  slots : ℕ
  pos : 0 < slots
  T : Type
  [finite : Fintype T]
  mass : T → ℝ
  nn : ∀ t, 0 ≤ mass t
  total : ∑ t, mass t = 1
  build : T × Word S.A slots ≃ q.R
  weight : ∀ t v, q.ν.real {build (t,v)} = mass t * Line.Iid.weight S.ν v
  placed : ∀ t, S.Placed (fun v => q.word (build (t,v)))

attribute [instance] Slotted.finite

namespace Deck
variable (S : Deck A)

def single : Pack A where
  R := S.A
  ν := S.ν
  word := S.letter
  positive := fun j => (S.len j).symm ▸ S.positive

def first : Unit × Word S.A 1 ≃ S.A where
  toFun z := z.2 0
  invFun a := ((),fun _ => a)
  left_inv := by
    rintro ⟨⟨⟩,z⟩
    refine Prod.ext ?_ ?_
    · rfl
    exact funext fun j => congrArg z (Subsingleton.elim _ _)
  right_inv := fun _ => rfl

def initial : Slotted S where
  q := S.single
  slots := 1
  pos := Nat.one_pos
  T := Unit
  mass := fun _ => 1
  nn := fun _ => zero_le_one
  total := by simp
  build := S.first
  weight := by
    intro t v
    change S.ν.real {v 0} = 1 * Line.Iid.weight S.ν v
    simp [Line.Iid.weight]
  placed := fun _ => Placed.free

instance inhabited : Nonempty (Slotted S) := ⟨S.initial⟩

end Deck

namespace Slotted

variable (Q : Slotted S)
variable {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    [Fintype A] (p : Normal F K D I V i r)

def stats : Packet := Q.q.data p Q.slots Q.pos

theorem lower :
    (Q.stats p).information ≤ (dimH K).toReal * (Q.stats p).lyapunov := (Q.q.rate p).2

theorem optimum (S : Deck A) {c : ℝ} (hc : 0 < c) :
    ∃ Q : Slotted S, ∀ T : Slotted S,
      (Q.stats p).perSlot (dimH K).toReal - c < (T.stats p).perSlot (dimH K).toReal :=
  near_minimum (fun Q : Slotted S => Q.stats p) (fun Q => Q.lower p) hc

end Slotted
end Shield

end CutOverlaps.History.Sets
