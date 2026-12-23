import CutOverlaps.HistoryStageClasses

/-! Extend each restricted decoder to the same type, by sending
records outside the current public class to a single representative.
Empty classes are never observed. -/

noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Cylinder
open DistinctPressure Pressure Pressure.Interval PacketGain
open Phase (period period_pos)
local notation "seg" => Icc (0:ℝ) 1
variable {σ : Type*} [Fintype σ] [Nonempty σ] {G : Generators σ}
    {K : Set unitInterval} {q : Source K} {l m b E H F s : ℕ}
    {B : Fin s → Piece G} {a : Piece G} {J T X V : Type}

variable {Z : Type} [Nonempty Z] {p : Z → X} {M : Z → Piece G}

def chosen (p : Z → X) (u : X) :=
  if h : ∃ z, p z = u then Classical.choose h else Classical.arbitrary Z

def clip (p : Z → X) (u : X) (z : Z) := if p z = u then z else chosen p u

theorem clips {z : Z} {u : X} (eq : p z = u) : clip p u z = z := if_pos eq

theorem common_class (p : Z → X) (u : X) (z : Z) :
    p (clip p u z) = p (chosen p u) := by
  by_cases eq : p z = u
  · rw [clips eq,eq,chosen,dif_pos (show ∃ z, p z = u from ⟨z,eq⟩)]
    exact (Classical.choose_spec (show ∃ z, p z = u from ⟨z,eq⟩)).symm
  rw [clip,if_neg eq]

theorem ClassStable.restrict (yes : ClassStable a M p E) (u : X) :
    stable a (M ∘ clip p u) (clip p u) E :=
  fun x y => yes _ _ ((common_class p u x).trans (common_class p u y).symm)

end CutOverlaps.History.Cylinder
