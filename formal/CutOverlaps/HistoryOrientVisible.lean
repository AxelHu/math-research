import CutOverlaps.HistoryOrientAlign

/-! Transfer a single visible label to the actual row without
changing its law or any of the pointwise derivative entropies. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory
open scoped Classical
namespace CutOverlaps.History.Oriented
open Cells Phase Components GroupGain Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {D : ℝ} {i : A} {r : ℂ}
  {F : RealMultipliers.OpenFamily Ω φ}
  {L : Bool → List A} {T : ℕ → Bool → List A} {q : Pack A} {J N m : ℕ}

open RealMultipliers (word_append)
local notation "W" => RealMultipliers.word φ
variable {z w : ℂ} {x y a h ε : ℝ}

variable  {C η δ : ℝ}

variable {X Y Z : Type} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure Y} [IsProbabilityMeasure ν]
    {τ : Measure Z} [IsProbabilityMeasure τ] {n k j l b c e u v t M : ℕ}
    {a₀ B : ℝ}

variable {U : X → List A} {U' : Y → List A}

open MobiusOverlaps.Cuts (Word)
open Macro (seam letter head paired head_weight depth width)

namespace Packing
variable {H : Type} (h : Packing q m μ U) (idx : X → H)

def visible := Dictionary.label (idx ∘ h.put.symm)

theorem read (N : ℕ) (z : ℂ) :
    entropy μ univ (Lens.polar D N (fun x => deriv (W (U x)) z))
        (Dictionary.label idx) =
      entropy (q.roll m) univ
        (Lens.polar D N (fun w => deriv (W (q.row w)) z)) (h.visible idx) := by
  have mp := h.rolls
  let O := Lens.polar D N (fun w : Word q.R m => deriv (W (q.row w)) z)
  have eq : (h.visible idx).read mp.measurable = Dictionary.label idx := by
    apply Cells.ext
    intro x
    ext y
    change idx (h.put.symm (h.put y)) = idx (h.put.symm (h.put x)) ↔ idx y = idx x
    simp only [Equiv.symm_apply_apply]
  have labels : O.read mp.measurable = Lens.polar D N (fun x => deriv (W (U x)) z) := by
    have e : U = q.row ∘ h.put := funext h.shape
    conv_rhs => rw [e]
    apply Cells.ext
    intro x
    unfold O Lens.polar
    split <;> rfl
  have t := read_entropy mp.measurable μ O (h.visible idx)
  rw [mp.map_eq,eq,labels] at t
  exact t

omit [Fintype X] [MeasurableSingletonClass X] [IsProbabilityMeasure μ] in
theorem thin (ok : ∀ x y, idx y = idx x → ∀ z ∈ I, dist (W (U x) z) (W (U y) z) ≤ period N)
    (u v : Word q.R m) (near : v ∈ (h.visible idx).atPoint u) (hz : z ∈ I) :
    dist (W (q.row u) z) (W (q.row v) z) ≤ period N := by
  have e := ok (h.put.symm u) (h.put.symm v) near z hz
  rwa [h.shape,h.shape,Equiv.apply_symm_apply,Equiv.apply_symm_apply] at e

end Packing

end CutOverlaps.History.Oriented
