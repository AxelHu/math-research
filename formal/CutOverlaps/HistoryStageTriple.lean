import CutOverlaps.HistoryStageTest
import CutOverlaps.PacketGainBasePublic

/-! The public part of the middle record is already a function
of that record. Keep a single copy of it in the packet label. -/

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
open Cells Dictionary

theorem flip {q : Source K} {X Y : Cells q.A}
    (h : Separate q.ν X Y) : Separate q.ν Y X := by
  intro z
  rw [inter_comm,mul_comm]
  exact h z

theorem hide {Y D : Cells q.A} (ref : Y.refines D) : D.pair Y = Y :=
  Cells.ext fun x => inter_eq_right.mpr (ref x)

theorem count_three {I P₀ V₀ : Type} {q : Source K} (u : q.A → I)
    (y : q.A → J) (v : q.A → V₀) (r : q.A → T) (t : q.A → X)
    (p : q.A → P₀)
    (ref : (label y).refines (label p))
    (one : (label u).refines (label r)) (last : (label v).refines (label t))
    (free : Separate q.ν (label u) ((label y).pair (label v)))
    (old : Separate q.ν (label v) (label y))
    {b₁ b₂ b₃ α : ℝ}
    (paid : Dictionary.price q.ν p + b₁ + b₂ + b₃ ≤ α*m)
    (P : Word q.A l → V)
    (h₁ : ∀ i, Route.stage q i P (label r) ((label y).pair (label v)) b₁)
    (h₂ : ∀ i, Route.stage q i P (label y) ((label p).pair (label v)) b₂)
    (h₃ : ∀ i, Route.stage q i P (label t) (label p) b₃) :
    Clock.FromRight q (tripleLabel r y t) P (α*l*m) := by
  have forget := hide ref
  have full := hide ((Cells.fst _ (label v)).trans ref)
  have f : Separate q.ν (label u) ((label p).pair ((label y).pair (label v))) := by
    rw [full]; exact free
  have o : Separate q.ν (label v) ((label p).pair (label y)) := by
    rw [forget]; exact old
  have cost := PacketGain.public_cost q.ν f o one (Cells.snd _ _) last
  rw [full,forget] at cost
  have eq : label (tripleLabel r y t) = PacketGain.base (label r) (label y) (label t) := by
    unfold tripleLabel
    rw [pair_label r _,pair_label y t]
    rfl
  refine Route.combine q P _ (b := α*m) (by exact le_of_eq (by ring)) fun i => ?_
  have middle := ((Cells.fst _ (label v)).trans ref).pair (Cells.snd _ _)
  refine (Route.three q i P _ ?_ middle (Cells.fst _ _) (Cells.fst _ _)
    ((Cells.snd _ _).trans last) (h₁ i) (h₂ i) (h₃ i)).trans (add_le_add le_rfl paid)
  rw [Dictionary.price,eq]
  exact cost.le

end CutOverlaps.History.Cylinder
