import CutOverlaps.PacketGainSplitWitness

/-! Exact decomposition of the packet product, including its
two copies of the common suffix and the fixed outer actions. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Cells Phase Components TestGeometry Pressure Pressure.Interval
open scoped Pointwise

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k c a : ℕ} {B : Type}

namespace ThreeSegment
open Guarding
open SlotLaw Line CollisionSum
variable {o : Source K} {w : LipEnd unitInterval → ℝ}
    (s : ThreeSegment G) (r : Original G o)
    (analytic : ∀ i, AnalyticOnNhd ℝ (G.map i) unitInterval)
    (h : Invariant G K) (law : G.family.system.Target n w)
    (hn : 0 < n) (hm : 0 < m)
variable {S : SlotLaw G} (t : Template S o r)
local notation "Q" => s.draw r analytic h law hn hm
local notation "U" => s.target r analytic h law hn hm
local notation "E" => s.extras r analytic h law hn hm
local notation "V" => s.copies r analytic h law hn hm
local notation "T" => (fun a : (Q).A => (E a,V a))
local notation "D" => s.E × Word t.T m
local notation "F" => Word S.A (m*o.slots)
local notation "R" => s.E × Word o.A m
local notation "X" => Scale.Support G.family.system n


set_option maxHeartbeats 1200000
local notation "O" => ThreeSegment.original s r analytic h law hn hm
local notation "P" => (G.family.system.letters.card:ℝ)


def tested (x : Scale.Support G.family.system n) : Piece G := Piece.join ⟨n,x⟩ s.suffix

def fixedRow (e : Row (s.E × Word t.T m) k) : Pattern S k (m*o.slots) where
  outer i := s.outer (e i).1
  guard i u := (s.bridge (e i).1).join ((r.row (t.batch m ((e i).2,u))).join s.suffix)
  free i := ((t.batch_placed (e i).2).after s.suffix).before (s.bridge (e i).1)

variable (e : Row (s.E × Word t.T m) k) (b : Row (Scale.Support G.family.system n) k) (u : Row (Word S.A (m*o.slots)) k)

theorem step_eq (i : Fin k) :
    (s.fixedRow r t e).step (fun i => s.tested (b i)) u i =
      (O).piece (s.packetLetter r analytic h law hn hm (s.fill (m := m) r t (e i,u i)) (b i)) := by
  exact congrArg (s.outer (e i).1).join (Piece.join_assoc ⟨n,b i⟩ s.suffix
    ((s.bridge (e i).1).join ((r.row (t.batch m ((e i).2,u i))).join s.suffix)))

theorem product_eq :
    (s.fixedRow r t e).product (fun i => s.tested (b i)) u = s.productRow r analytic h law hn hm (fun i => s.fill (m := m) r t (e i,u i)) b := by
  unfold productRow LongRow.array Pattern.product
  rw [packed]
  exact congrArg pack (congrArg List.ofFn (funext (s.step_eq r analytic h law hn hm t e b u)))

theorem cap {L : ℕ} (bound : ∀ i, ((O).piece i).length ≤ L) :
    ((s.fixedRow r t e).product (fun i => s.tested (b i)) u).length ≤ L*k := by
  apply (s.fixedRow r t e).length
  intro i
  rw [s.step_eq r analytic h law hn hm t]
  exact bound _

end ThreeSegment
end DistinctPressure.PacketGain
