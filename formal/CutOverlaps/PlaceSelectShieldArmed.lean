import CutOverlaps.PlaceSelectShieldAlign

/-! A differing target forces a displacement on one of the two
adjacent guards. The initial prefix has zero displacement. -/
noncomputable section
open Set Metric Filter Topology HolomorphicOverlaps AnalyticOverlaps.Field
open DistinctPressure.PacketGain.Guarding
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets.Shield

variable {A : Type*} [Fintype A] [Nonempty A] {I V U W Ω Δ K : Set ℂ} {φ : A → ℂ → ℂ}
    {o : ℂ} {f : List A}

open MobiusOverlaps.Cuts DistinctPressure DistinctPressure.Pressure
open scoped Pointwise

local notation "run" => RealMultipliers.word φ

variable {d l k m : ℕ} {S : Deck A}
open CollisionSum
omit [Fintype A]

def Large (φ : A → ℂ → ℂ) (I : Set ℂ) (k : ℕ) (a b : List A) : Prop :=
  ∃ x ∈ I, period k < dist (RealMultipliers.word φ a x) (RealMultipliers.word φ b x)

section
omit [Nonempty A]

theorem test_small {a b : List A} (no : ¬ Large φ I k a b) (x : ℂ) (hx : x ∈ I) :
    dist (run a x) (run b x) ≤ period k := le_of_not_gt fun h => no ⟨x,hx,h⟩

theorem joined (r : Context φ I) {a b p : List A}
    (yes : Large φ I k (a ++ p) (b ++ p)) : Large φ I k a b := by
  obtain ⟨x,hx,high⟩ := yes
  rw [app,app] at high
  exact ⟨_,r.keep p hx,high⟩

end

namespace Pattern
variable (h : Pattern S d l) (a b : Fin d → List A) (w : Row (Word S.A l) d)

def armed (φ : A → ℂ → ℂ) (I : Set ℂ) (u : ℕ) (i : Fin d) : Prop :=
  Large φ I u (h.sent a w i) (h.sent b w i) ∨ Large φ I u (h.endAt a w i) (h.endAt b w i)

def active (φ : A → ℂ → ℂ) (I : Set ℂ) (u j : ℕ) : Prop :=
  ∃ i : Fin d, i.val+1 = j ∧ h.armed a b w φ I u i

omit [Nonempty A] in
theorem preceding (r : Context φ I) {u : ℕ} (i : Fin d)
    (large : Large φ I u (h.incoming a w i) (h.incoming b w i)) :
    h.active a b w φ I u i.val := by
  have atStart := joined r large
  change Large φ I u (start (h.step a w) i.val) (start (h.step b w) i.val) at atStart
  cases e : i.val with
  | zero =>
    rw [e,start_zero,start_zero] at atStart
    obtain ⟨x,_,impossible⟩ := atStart
    rw [dist_self] at impossible
    exact ((period_pos u).not_gt impossible).elim
  | succ j =>
    let t : Fin d := ⟨j,by omega⟩
    rw [e,h.arrived _ _ t,h.arrived _ _ t] at atStart
    exact ⟨t,rfl,.inr atStart⟩

theorem fight {r : Context φ I} (z : r.Reserve) (cap : (h.product a w).length ≤ m)
    (i : Fin d) (big : ∃ x ∈ I, 2*period k < dist (run (a i) x) (run (b i) x)) :
    ∃ s, h.active a b w φ I (z.fees.D*m+k) (adjacent i s) := by
  let u := z.fees.D*m+k
  by_cases hit : Large φ I u (h.sent a w i) (h.sent b w i)
  · exact ⟨true,i,rfl,.inl hit⟩
  refine ⟨false,h.preceding a b w r i ?_⟩
  by_contra miss
  obtain ⟨x,hx,large⟩ := big
  have len : (h.incoming a w i).length ≤ m := by
    rw [h.factor a w i,endAt,sent,List.length_append,List.length_append,List.length_append] at cap
    omega
  have low := z.fees.lower (h.incoming a w i)
    (r.local_in (r.keep (a i) hx)) (r.local_in (r.keep (b i) hx)) len
  have gap : dist (run (h.incoming a w i) (run (a i) x))
      (run (h.incoming a w i) (run (b i) x)) ≤ period u + period u := by
    have near := test_small hit x hx
    rw [sent,sent,app,app] at near
    exact (dist_triangle_right _ _ (run (h.incoming b w i) (run (b i) x))).trans
      (add_le_add near (test_small miss _ (r.keep (b i) hx)))
  apply large.not_ge
  refine low.trans ((mul_le_mul_of_nonneg_left gap (by positivity)).trans_eq ?_)
  rw [mul_add,← two_mul,show u = z.fees.D*m+k from rfl,period,period,tolerance_cost,
    Nat.cast_add,add_sub_cancel_left]

end Pattern

end CutOverlaps.History.Sets.Shield
