import CutOverlaps.HistoryStageWords
import CutOverlaps.HistoryStageRestrict
import CutOverlaps.HistoryStageTest

/-! Explicit visible suffixes at each tested site. The external
data include all marker indices and the public class, and no other
part of the middle record. -/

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
variable {Z : Type} [MeasurableSpace Z] [MeasurableSingletonClass Z] [Fintype Z] [Nonempty Z]
variable [NeZero s] {n : ℕ} {o : Source K} (r : Original G o)
    (ν : Measure Z) [IsProbabilityMeasure ν] (a : Piece G)
    (B : Fin s → Piece G) (A L M : Z → Piece G)
    (analytic : ∀ i, AnalyticOnNhd ℝ (G.map i) seg)
    (h : Invariant G K) {w : LipEnd unitInterval → ℝ}
    (law : G.family.system.Target n w) (hn : 0 < n) (hm : 0 < m)

local notation "S" => three ν a B A L M
local notation "Q" => ThreeSegment.draw S r analytic h law hn hm
local notation "U" => ThreeSegment.target S r analytic h law hn hm
local notation "R" => ThreeSegment.copies S r analytic h law hn hm
local notation "Y" => ThreeSegment.extras S r analytic h law hn hm
local notation "O" => ThreeSegment.original S r analytic h law hn hm
local notation "Z₀" => fun x : Source.A Q => Prod.snd (Y x)
local notation "J₀" => fun x : Source.A Q => Prod.fst (Y x)
open Cells Dictionary

def outside (p : Z → X) (e : Tickets s × Z) := (e.1,p e.2)

theorem shown_front :
    Shown O a B (fun u => ((J₀) u).1) (fun _ => ()) U
      (fun _ x => ⟨n,x⟩) ((label Y).pair (label R)) := by
  intro u v same
  have e : Y v = Y u := same.1
  have copy : R v = R u := same.2
  have left := first_slot r ν a B A L M (Y v) (R v) (U v)
  have right := first_slot r ν a B A L M (Y u) (R u) (U u)
  change ∃ T T' S', Split ((S).render r (Y v) (R v) (U v)) T
    (strip a (B (Y u).1.1) ⟨n,U v⟩) S' ∧
    Split ((S).render r (Y u) (R u) (U u)) T' (strip a (B (Y u).1.1) ⟨n,U u⟩) S'
  rw [e,copy] at left ⊢
  exact ⟨_,_,_,left,right⟩

theorem shown_middle (p : Z → X) :
    Shown O a B (fun u => ((J₀) u).2.1) (fun u => p ((Z₀) u)) Z₀
      (fun t => M ∘ clip p t) ((label (outside p ∘ Y)).pair (label R)) := by
  intro u v same
  have eq : ((Y v).1,p (Y v).2) = ((Y u).1,p (Y u).2) := same.1
  obtain ⟨marks,aux⟩ := Prod.mk.inj eq
  have copy : R v = R u := same.2
  have left := middle_slot r ν a B A L M (Y v) (R v) (U v)
  have right := middle_slot r ν a B A L M (Y u) (R u) (U u)
  have suffix : strip a (B (Y v).1.2.2) (r.row (R v)) =
      strip a (B (Y u).1.2.2) (r.row (R u)) := by rw [marks,copy]
  rw [suffix,marks] at left
  change ∃ T T' S', Split ((O).piece v) T
    (strip a (B (Y u).1.2.1) (M (clip p (p (Y u).2) (Y v).2))) S' ∧
    Split ((O).piece u) T'
      (strip a (B (Y u).1.2.1) (M (clip p (p (Y u).2) (Y u).2))) S'
  rw [clips aux,clips rfl]
  exact ⟨_,_,_,left,right⟩

theorem shown_old (p : Z → X) :
    Shown O a B (fun u => ((J₀) u).2.2) (fun _ => ()) R
      (fun _ => r.row) (label (outside p ∘ Y)) := by
  intro u v same
  have eq : ((Y v).1,p (Y v).2) = ((Y u).1,p (Y u).2) := same
  have left := old_slot r ν a B A L M (Y v) (R v) (U v)
  have right := old_slot r ν a B A L M (Y u) (R u) (U u)
  rw [(Prod.mk.inj eq).1] at left
  exact ⟨_,_,_,left,right⟩

end CutOverlaps.History.Cylinder
