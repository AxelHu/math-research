import CutOverlaps.PacketGainSampleLift
import CutOverlaps.HistoryStageOneReady

/-! The separated branch uses just one fair ticket and the
target word in addition to the independent dial. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Cells Components TestGeometry Pressure Pressure.Interval
open CutOverlaps.History.Cylinder
open scoped Pointwise

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k c a : ℕ} {B : Type}


namespace Stage


theorem Extract.second {A X : Type}
    [MeasurableSpace A] [MeasurableSingletonClass A] [Finite A]
    [MeasurableSpace X] [MeasurableSingletonClass X] [Finite X]
    (γ : Measure A) [IsProbabilityMeasure γ] (μ : Measure X) [IsProbabilityMeasure μ] :
    Extract γ μ (μ.prod γ) (fun a x => (x,a)) :=
  fun _ => integral_prod_symm _ Integrable.of_finite

variable {s t j : ℕ} [NeZero s] (f g : σ) (d : Piece G) (marks : Fin s → Piece G)
    (analytic : ∀ i, AnalyticOnNhd ℝ (G.map i) unitInterval)
    (h : Invariant G K) {w : LipEnd unitInterval → ℝ}
    (law : G.family.system.Target n w) (hn : 0 < n)

local notation "S" => onePacket (Clock.dialLaw t j) d marks (Clock.dial G f g t j)
local notation "Q" => OneSegment.draw S analytic h law hn
local notation "R" => CutOverlaps.History.Cylinder.original (Clock.dialLaw t j)
    d marks (Clock.dial G f g t j) analytic h law hn

def single_draw (t j : ℕ) : Clock.Draw (CutOverlaps.History.Cylinder.original
    (Clock.dialLaw t j) d marks (Clock.dial G f g t j) analytic h law hn) f g t j := by
  letI : MeasurableSpace (Scale.Support G.family.system n) := ⊤
  letI : MeasurableSingletonClass (Scale.Support G.family.system n) := ⟨fun _ => trivial⟩
  letI : Nonempty (Scale.Support G.family.system n) := Scale.support_nonempty _ _
  exact {
    X := Fin s × Scale.Support G.family.system n
    μ := (coin s).prod (targetLaw law)
    rest := fun x => ((d.join (marks x.1)).join ⟨n,x.2⟩).join d
    build := fun z x => ((x.1,z),x.2)
    action := fun _ _ _ => rfl
    law := (Extract.second (Clock.dialLaw t j) (coin s)).left (targetLaw law) }

theorem single_prepared {δ : ℝ} {H N F : ℕ}
    (test : OneTests G analytic d marks n H F δ)
    (small : count (Clock.Dial t j) ≤ δ/4*n)
    (short : (t+j) ≤ H*n)
    (len : H+4 ≤ N) (mass : δ+letterCost G ≤ N) :
    Clock.Prepared G Q f g N n t j := by
  have early (z : Clock.Dial t j) : (Clock.dial G f g t j z).length ≤ H*n := by
    rw [Clock.dial_length]
    exact (Nat.add_le_add_left (Nat.le_of_lt_succ z.2.isLt) t).trans short
  obtain ⟨sized,bounded,_⟩ := test (Clock.dialLaw t j) (Clock.dial G f g t j)
    small early h law hn
  refine ⟨R,⟨single_draw f g d marks analytic h law hn t j⟩,?_,?_⟩
  · intro u
    exact ⟨(sized u).1,(sized u).2.trans (Nat.mul_le_mul_right n len)⟩
  exact (CutOverlaps.History.Route.choices (Q).ν id).trans
    (bounded.trans (mul_le_mul_of_nonneg_right mass (Nat.cast_nonneg n)))

end Stage
end DistinctPressure.PacketGain
