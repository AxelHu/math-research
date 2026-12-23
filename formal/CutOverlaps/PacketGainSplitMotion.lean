import CutOverlaps.PacketGainSplitArmed
import CutOverlaps.PacketGainSplitKnown

/-! A displacement seen at either boundary of a guard remains
detectable just after every inserted word in that guard. -/

noncomputable section
open Set Metric Filter Topology CutOverlaps MobiusOverlaps.Cuts
open CutOverlaps.Components CutOverlaps.Phase
open HolomorphicOverlaps AnalyticOverlaps.Field
open scoped Classical Pointwise
namespace DistinctPressure.PacketGain.Guarding
open Pressure Pressure.Interval

variable {σ : Type*} [Fintype σ] [Nonempty σ] {G : Generators σ}
    {φ : σ → ℂ → ℂ} {n : ℕ}

variable {d l k m : ℕ} {S : SlotLaw G}
open CollisionSum
namespace Pattern
variable {r : Atlas G} (z : r.Reserve) (h : Pattern z.S d l)
    (a b : Fin d → Piece G) (w : Row (Word z.S.A l) d)
local notation "E" => z.positions d l

theorem motion (cap : (h.product a w).length ≤ m)
    (same : ∀ i, (a i).length = (b i).length)
    (i : Fin d) {j : Fin l} (t : Division z.S (h.guard i) j)
    (hk : 0 < k) (yes : h.armed a b w k i) :
    Large (z.fees.amplify m k) (h.next a w i t) (h.next b w i t) := by
  rcases yes with left | right
  · by_contra no
    let p := (t.pre (w i)).join (z.S.letter (w i j))
    have len : p.length ≤ m := by
      rw [h.split a w i t,next,past,joined_length,joined_length,joined_length] at cap
      rw [show p = (t.pre (w i)).join (z.S.letter (w i j)) from rfl,joined_length]
      omega
    have lo := z.fees.extend_back (h.sent_eq a b w same i) hk len (test_small no)
    obtain ⟨x,hx⟩ := left
    exact hx.not_ge (lo x)
  rw [h.stepAt a w i t,h.stepAt b w i t] at right
  obtain ⟨x,hx⟩ := joined right
  refine ⟨x,lt_of_le_of_lt (History.Jet.anti ?_) hx⟩
  exact Nat.le_mul_of_pos_left _ (Nat.mul_pos z.fees.charge (Nat.succ_pos _))

theorem awake (i : Fin d) (yes : h.active a b w k (i.val+1)) :
    h.armed a b w k i := by
  obtain ⟨j,eq,hj⟩ := yes
  rwa [show j = i from Fin.ext (Nat.add_right_cancel eq)] at hj

theorem before_length (cap : (h.product a w).length ≤ m)
    (i : Fin d) {j : Fin l} (t : Division z.S (h.guard i) j) :
    (h.next a w i t).length ≤ m ∧ (h.future a w i t).length ≤ m := by
  rw [h.split a w i t,joined_length] at cap
  omega

end Pattern
end DistinctPressure.PacketGain.Guarding
