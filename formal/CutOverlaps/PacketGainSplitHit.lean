import CutOverlaps.PacketGainSplitMotion

/-! Every insertion in an activated guard meets the hypotheses
of the two-sided entropy estimate. -/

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

local notation "W" => Row (Word z.S.A l) d

theorem insertions {ε : ℝ} (nn : 0 ≤ ε) (hk : 0 < k)
    (cap : ∀ w, (h.product a w).length ≤ m)
    (cap' : ∀ w, (h.product b w).length ≤ m)
    (same : ∀ i, (a i).length = (b i).length)
    (near : ∀ i x, dist ((a i).act x) ((b i).act x) ≤ ε)
    (room : d*ε ≤ period (z.fees.need m))
    (success : W → Prop)
    (final : ∀ w, success w → ∀ x : unitInterval,
      dist ((h.product a w).act x) ((h.product b w).act x) ≤
        period (z.fees.terminal m (z.M*(z.fees.amplify m k))))
    (i : Fin d) (yes : ∀ w, success w → h.active a b w k (i.val+1))
    (j : Fin l) :
    ∃ p q u v, z.Hit E success (toLex (i,j)) m (z.fees.amplify m k) p q u v := by
  obtain ⟨t⟩ := divide (h.free i) j
  refine ⟨fun w => h.past a w i t, fun w => h.past b w i t,
    fun w => h.future a w i t, fun w => h.future b w i t,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact Nat.mul_pos (Nat.mul_pos z.fees.charge (Nat.succ_pos _)) hk
  · intro w
    exact congrArg (· + (t.pre (w i)).length) (h.sent_eq a b w same i)
  · exact fun w => (h.before_length z b w (cap' w) i t).1
  · exact fun w => (h.before_length z a w (cap w) i t).2
  · exact fun w v eq =>
      ⟨h.past_read z a w i j t v eq,h.past_read z b w i j t v eq⟩
  · exact fun w v eq =>
      ⟨h.future_read z a w i j t v eq,h.future_read z b w i j t v eq⟩
  · exact fun w x => (h.sent_close a b w r nn near i ((t.pre (w i)).act x)).trans room
  · intro w hw x
    have f := final w hw x
    rw [h.split a w i t,h.split b w i t] at f
    exact f
  exact fun w hw => h.motion z a b w (cap w) same i t hk (h.awake z a b w i (yes w hw))

end Pattern
end DistinctPressure.PacketGain.Guarding
