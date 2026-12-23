import CutOverlaps.HistoryScanShift

/-! The nominal depth is linear in the common rotation. Use
one constant for the total uncertainty of a fixed fresh row,
uniformly in all internal lengths and in the old prefix. -/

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

variable [Fintype A] (g : Ground F K D I V i r)
include g

theorem reading (x : p.Wheel) (small : x.1.2.val ≤ h/2) (early : t.val ≤ h/2) :
    |Frame.charge φ (q.word (p.read (p.roll t x))) -
      (Frame.charge φ (q.word (p.read x)) + t.val*bits ‖r‖)| ≤ 2*toll g.data := by
  let O := mark i b s x.1.1.val
  let U := p.rest x.2
  let k := s+x.1.2.val
  have eq : q.word (p.read x) = clock O i k U := by
    rw [read,p.word,dial,clock,List.append_assoc]
  have new : q.word (p.read (p.roll t x)) = clock O i (k+t.val) U := by
    have a : (x.1.2+t).val = x.1.2.val+t.val := by
      rw [Fin.val_add,Nat.mod_eq_of_lt (by omega)]
    simp only [read,roll,p.word,dial,clock,O,U,k,a,List.append_assoc,Nat.add_assoc]
  rw [eq,new]
  have a := abs_le.mp (Frame.clock_charge g O U k)
  have d := abs_le.mp (Frame.clock_charge g O U (k+t.val))
  rw [Frame.depth_eq g] at a d
  rw [Nat.cast_add] at d
  exact abs_le.mpr ⟨by linarith only [a.2,d.1],by linarith only [a.1,d.2]⟩

theorem tariff (w : Word q.R m) :
    |Frame.charge φ (q.row w) - ∑ j, Frame.charge φ (q.word (w j))| ≤ m*toll g.data := by
  induction m with
  | zero =>
    simp [Pack.row,Frame.charge,RealMultipliers.word,bits]
  | succ n ih =>
    let R := q.row (fun k : Fin n => w k.succ)
    have e : q.row w = q.word (w 0) ++ R := by
      rw [Pack.row,List.ofFn_succ,List.flatten_cons]
      rfl
    have h := abs_le.mp (ih (fun k => w k.succ))
    have k := abs_le.mp (Frame.appended g (q.word (w 0)) R)
    rw [e,Fin.sum_univ_succ,Nat.cast_succ]
    unfold R at *
    exact abs_le.mpr ⟨by linarith only [h.1,k.1],by linarith only [h.2,k.2]⟩

def initial (φ : A → ℂ → ℂ) (P : List A) (w : Word p.Wheel (m+1)) :=
  Frame.charge φ P + ∑ j, Frame.charge φ (q.word (p.read (w j)))

def expected (φ : A → ℂ → ℂ) (r : ℂ) (P : List A) (w : Word p.Wheel (m+1)) (t : Fin (h+1)) :=
  p.initial φ P w + ((m:ℝ)+1)*bits ‖r‖*t.val

def error (g : Ground F K D I V i r) (m : ℕ) := (3*((m:ℝ)+1)+2)*toll g.data

theorem accurate (P : List A) (hw : w ∈ p.ready (m+1) j) (early : t.val ≤ h/2) :
    |p.level φ r P w t - p.expected φ r P w t| ≤ error g m := by
  let v := p.turn t false w
  have e (k : Fin (m+1)) : v k = p.read (p.roll t (w k)) := by
    cases k using Fin.cases <;> simp [v,turn,spin,shifts]
  have a (k : Fin (m+1)) :
      |Frame.charge φ (q.word (v k)) - (Frame.charge φ (q.word (p.read (w k))) +
        t.val*bits ‖r‖)| ≤ 2*toll g.data := by
    rw [e]
    exact p.reading g (w k) (p.ready_at hw k).2 early
  have d := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum
    (s := Finset.univ) (fun k _ => a k))
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_const,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,nsmul_eq_mul,Nat.cast_succ] at d
  have c := tariff g v
  rw [Nat.cast_succ] at c
  have b := Frame.appended g P (q.row v)
  have f := Frame.clock_charge g (p.head P w) (p.suffix w t) (p.power w t)
  rw [←p.straight P hw early] at f
  unfold level expected initial error
  dsimp [v] at d c b
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp d).1,(abs_le.mp c).1,(abs_le.mp b).1,
    (abs_le.mp f).2],by linarith only [(abs_le.mp d).2,(abs_le.mp c).2,(abs_le.mp b).2,
      (abs_le.mp f).1]⟩

end Draw

end CutOverlaps.History.Sets.Scan
