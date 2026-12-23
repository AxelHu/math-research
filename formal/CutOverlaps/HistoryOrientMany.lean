import CutOverlaps.HistoryOrientPacking

/-! Expand independent draws of whole rows without introducing
any fresh randomness. Each row has one distinguished cut. -/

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

variable (P : X → List A) (R : Y → List A) (B : Z → List A)
  (L : Bool → List A) (T : ℕ → Bool → List A)

namespace Packing

def many [NeZero J] (h : Packing q n
    ((((Shift.env μ ν J).prod coin).prod coin).prod τ)
    (fun u => segment P R B L T u.1 u.2)) (m : ℕ) :
    Packing q (m*n) (law μ ν τ J m) (composite P R B L T m) := by
  induction m with
  | zero =>
    rw [zero_mul]
    refine ⟨⟨fun _ i => Fin.elim0 i,fun _ => (fun i => Fin.elim0 i,fun i => Fin.elim0 i),
      fun _ => Subsingleton.elim _ _,fun _ => Subsingleton.elim _ _⟩,?_,?_⟩
    · rintro ⟨x,y⟩
      rw [law,draw,markedDraw,Split.prod_weight,q.roll_weight]
      simp [copies,measureReal_def,Measure.pi_singleton,Line.Iid.weight]
    intro x
    simp [composite,Pack.row]
  | succ m ih =>
    have w := h.join ih
    have g : Packing q (n+m*n) (law μ ν τ J (m+1)) (composite P R B L T (m+1)) :=
      w.reindex (Macro.head _ _ m) Macro.head_weight (fun _ => rfl)
    exact g.resize (by rw [Nat.succ_mul,Nat.add_comm])

end Packing

end CutOverlaps.History.Oriented
