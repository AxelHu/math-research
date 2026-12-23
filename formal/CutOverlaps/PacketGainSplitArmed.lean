import CutOverlaps.PacketGainSplitAlign

/-! A target discrepancy forces a displacement at a neighboring
guard, measured directly on the real prefix products. -/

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

def Large (k : ℕ) (a b : Piece G) : Prop :=
  ∃ x : unitInterval, period k < dist (a.act x) (b.act x)

theorem test_small {a b : Piece G} (no : ¬ Large k a b) (x : unitInterval) :
    dist (a.act x) (b.act x) ≤ period k := le_of_not_gt fun h => no ⟨x,h⟩

theorem joined {a b p : Piece G} (yes : Large k (a.join p) (b.join p)) :
    Large k a b := by
  obtain ⟨x,hx⟩ := yes
  exact ⟨p.act x,hx⟩

theorem joined_length (a b : Piece G) : (a.join b).length = a.length+b.length := rfl

namespace Pattern
variable (h : Pattern S d l) (a b : Fin d → Piece G) (w : Row (Word S.A l) d)

def armed (u : ℕ) (i : Fin d) : Prop :=
  Large u (h.sent a w i) (h.sent b w i) ∨ Large u (h.endAt a w i) (h.endAt b w i)

def active (u j : ℕ) : Prop := ∃ i : Fin d, i.val+1 = j ∧ h.armed a b w u i

theorem preceding {u : ℕ} (i : Fin d)
    (large : Large u (h.incoming a w i) (h.incoming b w i)) :
    h.active a b w u i.val := by
  have atStart := joined large
  change Large u (start (h.step a w) i.val) (start (h.step b w) i.val) at atStart
  cases e : i.val with
  | zero =>
    rw [e,start_zero,start_zero] at atStart
    obtain ⟨x,impossible⟩ := atStart
    rw [dist_self] at impossible
    exact ((period_pos u).not_gt impossible).elim
  | succ j =>
    let t : Fin d := ⟨j,by omega⟩
    rw [e,h.arrived _ _ t,h.arrived _ _ t] at atStart
    exact ⟨t,rfl,.inr atStart⟩

theorem fight {r : Atlas G} (z : r.Reserve) (cap : (h.product a w).length ≤ m)
    (i : Fin d) (big : ∃ x, 2*period k < dist ((a i).act x) ((b i).act x)) :
    ∃ s, h.active a b w (z.fees.D*m+k) (adjacent i s) := by
  let u := z.fees.D*m+k
  by_cases hit : Large u (h.sent a w i) (h.sent b w i)
  · exact ⟨true,i,rfl,.inl hit⟩
  refine ⟨false,h.preceding a b w i ?_⟩
  by_contra miss
  obtain ⟨x,hx⟩ := big
  have len : (h.incoming a w i).length ≤ m := by
    rw [h.factor a w i,endAt,sent,joined_length,joined_length,joined_length] at cap
    omega
  have low := z.fees.lower_real (h.incoming a w i) ((a i).act x) ((b i).act x) len
  have gap : dist ((h.incoming a w i).act ((a i).act x))
      ((h.incoming a w i).act ((b i).act x)) ≤ period u + period u :=
    (dist_triangle_right _ _ ((h.incoming b w i).act ((b i).act x))).trans
      (add_le_add (test_small hit x) (test_small miss _))
  apply hx.not_ge
  refine low.trans ((mul_le_mul_of_nonneg_left gap (by positivity)).trans_eq ?_)
  rw [mul_add,← two_mul,show u = z.fees.D*m+k from rfl,period,period,tolerance_cost,
    Nat.cast_add,add_sub_cancel_left]

end Pattern
end DistinctPressure.PacketGain.Guarding
