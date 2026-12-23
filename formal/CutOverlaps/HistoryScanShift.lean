import CutOverlaps.HistoryScanTick

/-! An early clock changes by ordinary addition. Expose the
first clock without moving the inner remainder. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sets.Scan
open Cells Dictionary Angles TestGeometry DistinctPressure.PacketGain Phase Components
variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}
    {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    {X Y Z : Type}

open Clock (Dial dialLaw)
open Frame (mark clock)
variable {q : Pack A} {b : A} {s h N : ℕ}

namespace Draw
variable (p : Draw q i b s h)

open Disks
open Shield (toll)
open Frame (depth)
local notation "W" => RealMultipliers.word φ
variable {j : Fin (s+1)} {u t : Fin (h+1)}
    {w : Word p.Wheel (m+1)}

def suffix (w : Word p.Wheel (m+1)) (t : Fin (h+1)) :=
  p.rest (w 0).2 ++ q.row (fun j : Fin m => p.read (p.roll t (w j.succ)))

def power (w : Word p.Wheel (m+1)) (t : Fin (h+1)) := s+(w 0).1.2.val+t.val

def head (P : List A) (w : Word p.Wheel (m+1)) := P ++ mark i b s (w 0).1.1.val

def level (φ : A → ℂ → ℂ) (r : ℂ) (P : List A) (w : Word p.Wheel (m+1)) (t : Fin (h+1)) :=
  depth φ (p.head P w) (p.suffix w t) r (p.power w t)

theorem exposed (P : List A) (hw : w ∈ p.ready (m+1) j)
    (early : t.val ≤ h/2) (a : Bool) (room : a = true → t.val < h/2) :
    P ++ q.row (p.turn t a w) =
      clock (p.head P w) i (p.power w t + (if a then 1 else 0)) (p.suffix w t) := by
  have small := (p.ready_at hw 0).2
  have eq : ((w 0).1.2 + (if a then t+1 else t)).val =
      (w 0).1.2.val + t.val + (if a then 1 else 0) := by
    cases a
    · simp only [Bool.false_eq_true,if_false,Nat.add_zero]
      rw [Fin.val_add,Nat.mod_eq_of_lt (by omega)]
    · have high := room rfl
      have one : (1:Fin (h+1)).val = 1 := by
        change 1 % (h+1) = 1
        exact Nat.mod_eq_of_lt (by omega)
      simp only [if_true,←add_assoc,Fin.val_add,one]
      rw [Nat.mod_eq_of_lt (show (w 0).1.2.val+t.val < h+1 by omega),
        Nat.mod_eq_of_lt (by omega)]
  have top : q.word (p.turn t a w 0) =
      (mark i b s (w 0).1.1.val ++ List.replicate (p.power w t + if a then 1 else 0) i) ++
      p.rest (w 0).2 := by
    simp only [turn,spin,read,p.word,roll,dial,shifts,Fin.cases_zero,eq,power,Nat.add_assoc]
  have next (k : Fin m) : p.turn t a w k.succ = p.read (p.roll t (w k.succ)) := by
    simp only [turn,spin,shifts,Fin.cases_succ]
  simp only [Pack.row,List.ofFn_succ,List.flatten_cons,top,next,clock,head,suffix,List.append_assoc]

theorem straight (P : List A) (hw : w ∈ p.ready (m+1) j)
    (early : t.val ≤ h/2) :
    P ++ q.row (p.turn t false w) = clock (p.head P w) i (p.power w t) (p.suffix w t) := by
  simpa using p.exposed P hw early false (by simp)

theorem next (P : List A) (hw : w ∈ p.ready (m+1) j) (early : t.val < h/2) :
    P ++ q.row (p.turn t true w) =
      clock (p.head P w) i (p.power w t+1) (p.suffix w t) :=
  p.exposed P hw early.le true (fun _ => early)

end Draw

end CutOverlaps.History.Sets.Scan
