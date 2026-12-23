import CutOverlaps.HistoryStageOriginal
import CutOverlaps.HistoryStageLoad

/-! When the target itself is separated after the common anchor,
the remaining observation is the entire one-segment record. -/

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
variable [NeZero s] {n : ℕ}
    (ν : Measure Z) [IsProbabilityMeasure ν] (a : Piece G)
    (B : Fin s → Piece G) (A : Z → Piece G)
    (analytic : ∀ i, AnalyticOnNhd ℝ (G.map i) seg)
    (h : Invariant G K) {w : LipEnd unitInterval → ℝ}
    (law : G.family.system.Target n w) (hn : 0 < n)

local notation "S" => onePacket ν a B A
local notation "Q" => OneSegment.draw S analytic h law hn
local notation "U" => OneSegment.target S analytic h law hn
local notation "O" => original ν a B A analytic h law hn
open Dictionary Cells

theorem one_count :
    count (Q).A ≤ count (Fin s) + count Z + letterCost G * n := by
  letI := Scale.support_nonempty G.family.system n
  change count ((Fin s × Z) × Scale.Support G.family.system n) ≤ _
  rw [count_prod,count_prod]
  exact add_le_add le_rfl (count_target G n)

theorem one_right (o : Window a B n b E H F)
    (sure : stable a (fun u : Scale.Support G.family.system n => ⟨n,u⟩) id (E*n))
    (size : n+a.length ≤ b*n)
    (limit : ∀ z j, (A z).length + a.length + (B j).length + n + a.length ≤ H*n)
    (P : Word (Q).A l → V) (report : Clock.report Q P (F*l*n))
    {α : ℝ} (paid : count (Fin s) + count Z + (letterCost G*n / s + feeStamp n) ≤ α*n) :
    Clock.FromRight Q id P (α*l*n) := by
  let D := label (fun u : (Q).A => u.1)
  let W := fun _ : Unit => fun u : Scale.Support G.family.system n => (⟨n,u⟩ : Piece G)
  have tests : Test O a B n b E (fun u => u.1.1) (fun _ => ()) U W (fun _ => id)
      (label id) D := by
    refine ⟨one_fair ν a B A analytic h law hn,?_,?_,fun _ _ => size,fun _ => sure,?_⟩
    · intro u v hv
      have he : v.1 = u.1 := hv
      exact ⟨congrArg Prod.fst he,rfl⟩
    · intro u v hv eq
      exact Prod.ext (show v.1 = u.1 from hv) (show v.2 = u.2 from eq.symm)
    intro u v hv
    have he : v.1 = u.1 := hv
    have s₁ := one_slot ν a B A analytic h law hn v
    rw [he] at s₁
    exact ⟨_,_,_,s₁,one_slot ν a B A analytic h law hn u⟩
  have extra : entropy (Q).ν univ D (blank _) ≤ count (Fin s) + count Z :=
    (Route.choices (Q).ν (fun u => u.1)).trans_eq (count_prod _ _)
  have main := price_target Q U
  refine Route.combine Q P id (b := α*n) (by exact le_of_eq (by ring)) ?_
  intro i
  have atSite := tests.run o (NeZero.pos s)
    (one_short ν a B A analytic h law hn limit) P report i
  refine (Route.single Q i P id D atSite).trans (add_le_add le_rfl ?_)
  exact (add_le_add extra (add_le_add
    (div_le_div_of_nonneg_right main (Nat.cast_nonneg _)) le_rfl)).trans paid

end CutOverlaps.History.Cylinder
