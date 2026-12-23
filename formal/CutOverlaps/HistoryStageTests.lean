import CutOverlaps.HistoryStageShown
import CutOverlaps.HistoryStageJoint
import CutOverlaps.PacketGainEdge

/-! The three tests use different records but can share the same
set of markers and the same resolution exponent. -/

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
variable {c : ℕ}

theorem test_front (room : c + G.family.system.letters.card ≤ E) (size : n+a.length ≤ b*n) :
    Test O a B n b E (fun u => ((J₀) u).1) (fun _ => ()) U
      (fun _ x => ⟨n,x⟩) (fun _ => front G analytic a.value n c)
      (label (front G analytic a.value n c ∘ U)) ((label Y).pair (label R)) := by
  refine ⟨fresh_front r ν a B A L M analytic h law hn hm,?_,fun _ _ _ e => e.symm,
    fun _ _ => size,fun _ _ _ near => front_edge G analytic a room near,
    shown_front r ν a B A L M analytic h law hn hm⟩
  intro u v same
  have eq : Y v = Y u := same.1
  exact ⟨congrArg (fun x => x.1.1) eq,rfl⟩

theorem test_middle (p : Z → X) (sure : ClassStable a M p (E*n))
    (size : ∀ z, ((M z).join a).length ≤ b*n) :
    Test O a B n b E (fun u => ((J₀) u).2.1) (fun u => p ((Z₀) u)) Z₀
      (fun t => M ∘ clip p t) (clip p) (label Y)
      ((label (outside p ∘ Y)).pair (label R)) := by
  refine ⟨fresh_middle r ν a B A L M analytic h law hn hm p,?_,?_,fun _ _ => size _,
    sure.restrict,shown_middle r ν a B A L M analytic h law hn hm p⟩
  · intro u v same
    have eq : ((Y v).1,p (Y v).2) = ((Y u).1,p (Y u).2) := same.1
    obtain ⟨marks,aux⟩ := Prod.mk.inj eq
    exact ⟨congrArg (fun j => j.2.1) marks,aux⟩
  intro u v same e
  have eq : ((Y v).1,p (Y v).2) = ((Y u).1,p (Y u).2) := same.1
  obtain ⟨marks,aux⟩ := Prod.mk.inj eq
  change clip p (p (Y u).2) (Y u).2 = clip p (p (Y u).2) (Y v).2 at e
  rw [clips aux,clips rfl] at e
  exact Prod.ext marks e.symm

theorem test_old (p : Z → X)
    (room : c*n + Fintype.card o.A*m ≤ E*n)
    (size : ∀ v : Word o.A m, ((r.row v).join a).length ≤ b*n) :
    Test O a B n b E (fun u => ((J₀) u).2.2) (fun _ => ()) R
      (fun _ => r.row) (fun _ => oldTag o a.value.val n c)
      (label (oldTag o a.value.val n c ∘ R)) (label (outside p ∘ Y)) := by
  refine ⟨fresh_old r ν a B A L M analytic h law hn hm,?_,fun _ _ _ e => e.symm,
    fun _ => size,fun _ _ _ near => old_edge r a room near,
    shown_old r ν a B A L M analytic h law hn hm p⟩
  intro u v same
  have eq : ((Y v).1,p (Y v).2) = ((Y u).1,p (Y u).2) := same
  exact ⟨congrArg (fun j => j.2.2) (Prod.mk.inj eq).1,rfl⟩

end CutOverlaps.History.Cylinder
