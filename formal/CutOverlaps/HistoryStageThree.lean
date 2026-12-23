import CutOverlaps.HistoryStageTests
import CutOverlaps.HistoryStageLoad

/-! Posterior bound with exactly the three-segment label:
the public class and all the other extra data are recorded once. -/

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
open Dictionary

theorem three_right [Fintype X] [Nonempty X] {c : ℕ} {α : ℝ}
    (p : Z → X)
    (window : Window a B n b E H F)
    (first : c + G.family.system.letters.card ≤ E)
    (last : c*n + Fintype.card o.A*m ≤ E*n)
    (size : n+a.length ≤ b*n)
    (middle : ∀ z, ((M z).join a).length ≤ b*n)
    (old : ∀ v : Word o.A m, ((r.row v).join a).length ≤ b*n)
    (sure : ClassStable a M p (E*n))
    (short : ∀ u, ((O).piece u).length ≤ H*n)
    (paid : count (Tickets s) + count X + (letterCost G*n + count Z + count o.A*m) / s +
      3 * feeStamp n ≤ α*n)
    (P : Word (Q).A l → V) (report : Clock.report Q P (F*l*n)) :
    Clock.FromRight Q (threeLabel G analytic o Q a.value U R Y c) P (α*l*n) := by
  have h₁ := (test_front r ν a B A L M analytic h law hn hm first size).run
    window (NeZero.pos _) short P report
  have h₂ := (test_middle r ν a B A L M analytic h law hn hm p sure middle).run
    window (NeZero.pos _) short P report
  have h₃ := (test_old r ν a B A L M analytic h law hn hm p last old).run
    window (NeZero.pos _) short P report
  refine count_three (q := Q) U Y R (front G analytic a.value n c ∘ U)
    (oldTag o a.value.val n c ∘ R) (outside p ∘ Y)
    (fun _ _ e => congrArg (outside p) e)
    (fun _ _ e => congrArg (front G analytic a.value n c) e)
    (fun _ _ e => congrArg (oldTag o a.value.val n c) e)
    (fresh_target r ν a B A L M analytic h law hn hm)
    (fresh_row r ν a B A L M analytic h law hn hm) ?_ P h₁ h₂ h₃
  have pub := (Route.choices (Q).ν (outside p ∘ Y)).trans_eq (count_prod (Tickets s) X)
  have z : Dictionary.price (Q).ν Z₀ ≤ count Z := Route.choices (Q).ν _
  have all := div_le_div_of_nonneg_right
    (add_le_add (add_le_add (price_target Q U) z) (price_word Q o R)) (Nat.cast_nonneg s)
  simp only [add_div] at all paid
  linarith only [pub,all,paid]

end CutOverlaps.History.Cylinder
