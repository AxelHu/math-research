import CutOverlaps.PlaceSelectSpliceWeights
import CutOverlaps.PlaceSelectSpliceDrop
import DistinctPressure.DefectScales

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Shield
open DistinctPressure DistinctPressure.PacketGain Defect

variable {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    [Fintype A] (p : Normal F K D I V i r)

variable {M L J t : ℕ} {c θ ζ C τ : ℝ} (W : Plan φ I M)

local notation "dim" => ENNReal.toReal (dimH K)
local notation "surplus" => pressure K F dim


/-- All measured costs and the three actual tests at a single length.
No entropy conclusion about the new law is included. -/
structure Stage (Q : Slotted W.S) (L n J : ℕ) (c θ ζ C : ℝ) where
  q : Pack A
  target : Target φ I M n ↥(level F n)
  draw : Layout W target q (p.mass n) ((Q.stats p).copies W.b n * Q.slots) L
  full : draw.Complete
  baseline : ℕ
  newPart : Cells (Path q.R)
  oldPart : Cells (Path q.R)
  width : ℝ
  eta : ℝ
  error : ℝ
  readings : Layout.Evidence p draw (Q.stats p) ((Q.stats p).copies W.b n) J baseline newPart oldPart
    θ width eta error
  observed : draw.Detects p θ ζ C
  cost : q.chi φ ≤ p.mean n + (Q.stats p).copies W.b n * Q.q.chi φ +
      width + 7 * θ * n * c + error

namespace Stage
variable {W p} {Q : Slotted W.S} (z : Stage p W Q L n J c θ ζ C)

theorem decrease {j : ℕ} {b : ℝ}
    (live : 1 ≤ M) (large : Q.slots ≤ n) (nonneg : 0 ≤ c)
    (eps : 0 < θ) (small : θ < 1/2) (nn : 0 ≤ C)
    (margins : Scale.Margins θ j b ζ) (ok : Ready p W L n ζ)
    (windows : Pressure.bits M < θ * J)
    (budget : 7 * θ * (2*c) + 5 * θ + 2 * θ * Pressure.bits M ≤ surplus / 3)
    (errors : z.error + remainder C n ≤ surplus / 36 * n) :
    ∃ T : Slotted W.S, (T.stats p).perSlot dim ≤
      (Q.stats p).perSlot dim - surplus / (2 * (W.b + 1:ℝ)) := by
  let m := (Q.stats p).copies W.b n
  have slots : 0 < m * Q.slots :=
    Nat.mul_pos ((Q.stats p).copies_pos (Nat.cast_pos.mpr W.many) ok.positive) Q.pos
  obtain ⟨y,all,fee⟩ := z.draw.assemble p live p.mass_pos (p.mass_total n) slots
    eps small nn margins ok z.observed z.readings (c := c) z.cost windows
  have fall := planar_drop all p.gap.1.le p.cap nonneg eps small
    z.draw.total_bound (p.gain ok.positive) budget (fee.trans_le errors)
  exact ⟨z.draw.renew z.full p.mass_pos (p.mass_total n) slots,
    Packet.normalize (Nat.cast_nonneg W.b) p.gap.2.2 large rfl fall⟩

end Stage
end Shield

end CutOverlaps.History.Sets
