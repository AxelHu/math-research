import CutOverlaps.HistoryMacroOne

/-! Transport the observed label to the actual row by decoding the
packing. The same decoded label is used for every input point. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts DistinctPressure
open DistinctPressure.PacketGain Pressure Pressure.Interval
open scoped Classical
namespace CutOverlaps.History.Macro
open Cells Phase Tail Angles

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m M J k l c e u v N : ℕ} {a b d δ ε t : ℝ}
    {q : Source K} {D : Distortion.Data G.map Line.segment}

namespace Packing
variable {X I : Type} [MeasurableSpace X] [Fintype X] [MeasurableSingletonClass X]
    {μ : Measure X} [IsProbabilityMeasure μ] {F : X → Piece G}
    {r : Original G q} (h : Packing r m μ F) (idx : X → I)

def visible := Dictionary.label (idx ∘ h.put.symm)

theorem read (N : ℕ) (y : unitInterval) :
    entropy μ univ (Probe.scalar N (fun x => radial (deriv (F x).wordFun y)))
        (Dictionary.label idx) =
      entropy (Clock.row q m) univ
        (Probe.scalar N (fun w => radial (deriv (r.row w).wordFun y))) (h.visible idx) := by
  have mp := h.rolls
  let U := Probe.scalar N (fun w : Word q.A m => radial (deriv (r.row w).wordFun y))
  have eq : (h.visible idx).read mp.measurable = Dictionary.label idx := by
    apply Cells.ext
    intro x
    ext z
    change idx (h.put.symm (h.put z)) = idx (h.put.symm (h.put x)) ↔ idx z = idx x
    simp only [Equiv.symm_apply_apply]
  have labels : U.read mp.measurable = Probe.scalar N (fun x => radial (deriv (F x).wordFun y)) := by
    have e : F = r.row ∘ h.put := funext h.shape
    conv_rhs => rw [e]
    rfl
  have t := read_entropy mp.measurable μ U (h.visible idx)
  rw [mp.map_eq,eq,labels] at t
  exact t

omit [Fintype X] [MeasurableSingletonClass X] [IsProbabilityMeasure μ] in
theorem thin (ok : ∀ x z, idx z = idx x → ∀ y, dist ((F x).act y) ((F z).act y) ≤ period N)
    (u v : Word q.A m) (near : v ∈ (h.visible idx).atPoint u) (y : unitInterval) :
    dist ((r.row u).act y) ((r.row v).act y) ≤ period N := by
  have e := ok (h.put.symm u) (h.put.symm v) near y
  rwa [h.shape,h.shape,Equiv.apply_symm_apply,Equiv.apply_symm_apply] at e

end Packing

theorem same {X Y W : Type} (A : X → Piece G) (R : Y → Piece G) (B : W → Piece G)
    (L : Bool → Piece G) (T : Fin J → Piece G) (pos : 0 < M)
    (deep : ∀ x, (N:ℝ) ≤ (A x).cost)
    (u v : GroupGain.Draw (Gate.MultiEnv X Y J) W M) (eq : v.1 = u.1) (y : unitInterval) :
    dist ((Gate.composite A R B L T M u).act y) ((Gate.composite A R B L T M v).act y)
      ≤ period N := by
  cases M with
  | zero => exact (lt_irrefl _ pos).elim
  | succ m =>
    rw [Gate.composite_step,Gate.composite_step,eq]
    exact (Tail.span _ _ _).trans (Components.tolerance_anti (deep _))

end CutOverlaps.History.Macro
