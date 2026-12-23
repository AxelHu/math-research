import CutOverlaps.HistoryOrientSupply
import CutOverlaps.HistoryMacroBudget

/-! A probability-preserving ordering of whole packets. No
contraction or positivity assumptions on individual atoms are needed. -/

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

theorem seam_weight (q : Pack A) (u : Word q.R m) (v : Word q.R n) :
    (q.roll (m+n)).real {seam q.R m n (u,v)} =
      (q.roll m).real {u} * (q.roll n).real {v} := by
  rw [q.roll_weight,q.roll_weight,q.roll_weight]
  simp only [Line.Iid.weight,Fin.prod_univ_add,Macro.seam,Equiv.coe_fn_mk,
    Fin.append_left,Fin.append_right]

theorem seam_read (q : Pack A) (u : Word q.R m) (v : Word q.R n) :
    q.row (seam q.R m n (u,v)) = q.row u ++ q.row v := by
  simp only [Pack.row,List.ofFn_add,Macro.seam,Equiv.coe_fn_mk,Fin.append_right,List.flatten_append]
  exact congrArg (fun f : Word q.R m => q.row f ++ q.row v)
    (funext (Fin.append_left u v))

theorem letter_weight (q : Pack A) (x : q.R) :
    (q.roll 1).real {Macro.letter q.R x} = q.ν.real {x} := by
  rw [q.roll_weight]
  simp [Line.Iid.weight,Macro.letter]

theorem letter_read (q : Pack A) (x : q.R) :
    q.row (Macro.letter q.R x) = q.word x := by
  simp [Pack.row,Macro.letter]

structure Packing (q : Pack A) (m : ℕ) {X : Type} [MeasurableSpace X]
    (μ : Measure X) (U : X → List A) where
  put : X ≃ Word q.R m
  mass : ∀ x, μ.real {x} = (q.roll m).real {put x}
  shape : ∀ x, U x = q.row (put x)

namespace Packing

def packet (q : Pack A) : Packing q 1 q.ν q.word :=
  ⟨Macro.letter q.R,fun x => (letter_weight q x).symm,fun x => (letter_read q x).symm⟩

def row (q : Pack A) (p : ℕ) : Packing q p (q.roll p) q.row :=
  ⟨Equiv.refl _,fun _ => rfl,fun _ => rfl⟩

def join (h : Packing q m μ U) (g : Packing q n ν U') :
    Packing q (m+n) (μ.prod ν) (fun z => U z.1 ++ U' z.2) where
  put := (Equiv.prodCongr h.put g.put).trans (seam q.R m n)
  mass := by
    rintro ⟨x,y⟩
    change _ = (q.roll (m+n)).real {seam q.R m n (h.put x,g.put y)}
    rw [Split.prod_weight,h.mass,g.mass,seam_weight]
  shape := by
    rintro ⟨x,y⟩
    change U x ++ U' y = q.row (seam q.R m n (h.put x,g.put y))
    rw [seam_read,h.shape,g.shape]

def reindex (h : Packing q m ν U') (f : X ≃ Y)
    (weight : ∀ x, μ.real {x} = ν.real {f x})
    (agree : ∀ x, U x = U' (f x)) : Packing q m μ U :=
  ⟨f.trans h.put,fun x => (weight x).trans (h.mass _),fun x => (agree x).trans (h.shape _)⟩

def resize (h : Packing q m μ U) (length : m = n) : Packing q n μ U := length ▸ h

theorem rolls (h : Packing q m μ U) : MeasurePreserving h.put μ (q.roll m) :=
  CutOverlaps.History.Profile.preserved h.put h.mass

end Packing

end CutOverlaps.History.Oriented
