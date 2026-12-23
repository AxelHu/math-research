import CutOverlaps.PacketGainSlotsBatch
import CutOverlaps.PacketGainSlotsSeed

/-! The target, exterior record and all old templates can be
revealed without spending any of the independent old draws. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Cells Phase Components TestGeometry Pressure Pressure.Interval
open scoped Pointwise

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k c a : ℕ} {B : Type}

namespace ThreeSegment
open SlotLaw Line

variable {o : Source K} {w : LipEnd unitInterval → ℝ}
    (s : ThreeSegment G) (r : Original G o)
    (analytic : ∀ i, AnalyticOnNhd ℝ (G.map i) unitInterval)
    (h : Invariant G K) (law : G.family.system.Target n w)
    (hn : 0 < n) (hm : 0 < m)
variable {S : SlotLaw G} (t : Template S o r)
local notation "Q" => s.draw r analytic h law hn hm
local notation "Z" => ((s.E × Word t.T m) × Scale.Support G.family.system n)

def arrange : Z × Word S.A (m*o.slots) ≃ (Q).A where
  toFun z := ((z.1.1.1,t.batch m (z.1.1.2,z.2)),z.1.2)
  invFun a := (((a.1.1,((t.batch m).symm a.1.2).1),a.2),((t.batch m).symm a.1.2).2)
  left_inv := by
    rintro ⟨⟨⟨e,x⟩,u⟩,v⟩
    simp
  right_inv := by
    rintro ⟨⟨e,v⟩,u⟩
    simp

private theorem atom {E F : Type} [MeasurableSpace E] [MeasurableSpace F]
    (ν : Measure E) (μ : Measure F) [SFinite μ] (e : E) (f : F) :
    (ν.prod μ).real {(e,f)} = ν.real {e} * μ.real {f} := by
  rw [← Set.singleton_prod_singleton,measureReal_prod_prod]

theorem arrange_weight (z : Z) (v : Word S.A (m*o.slots)) :
    (Q).ν.real {s.arrange r analytic h law hn hm t (z,v)} =
      (s.ν.real {z.1.1} * (∏ i, t.mass (z.1.2 i)) * Scale.law G.family.system n w z.2) *
        Iid.weight S.ν v := by
  letI : MeasurableSpace (Scale.Support G.family.system n) := ⊤
  letI : MeasurableSingletonClass (Scale.Support G.family.system n) := ⟨fun _ => trivial⟩
  letI := row_prob o m
  change ((s.ν.prod (Clock.row o m)).prod (targetLaw law)).real
    {((z.1.1,t.batch m (z.1.2,v)),z.2)} = _
  rw [atom,atom,target_weight,t.batch_weight]
  ring

theorem arrange_placed (z : Z) :
    S.Placed (fun v => (s.original r analytic h law hn hm).piece
      (s.arrange r analytic h law hn hm t (z,v))) :=
  ((((t.batch_placed z.1.2).after s.suffix).before (s.bridge z.1.1)).before
    s.suffix).before ⟨n,z.2⟩ |>.before (s.outer z.1.1)

def retained : Template S Q (s.original r analytic h law hn hm) where
  T := Z
  build := s.arrange r analytic h law hn hm t
  mass z := s.ν.real {z.1.1} * (∏ i, t.mass (z.1.2 i)) * Scale.law G.family.system n w z.2
  nonneg _ := mul_nonneg (mul_nonneg measureReal_nonneg
    (Finset.prod_nonneg (fun _ _ => t.nonneg _))) (Scale.law_positive law _).le
  weight := s.arrange_weight r analytic h law hn hm t
  placed := s.arrange_placed r analytic h law hn hm t

end ThreeSegment
end DistinctPressure.PacketGain
