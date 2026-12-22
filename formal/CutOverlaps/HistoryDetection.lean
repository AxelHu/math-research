import CutOverlaps.HistoryBridge

/-! Failure of the preceding return forces a measurable displacement
at the end of every selected common word, with the tolerance indexed
by its incoming position. -/
noncomputable section
open Set MobiusOverlaps.Cuts HolomorphicOverlaps HolomorphicOverlaps.History
  AnalyticOverlaps.Guard
open scoped Classical
namespace CutOverlaps.History
open Components Slots


variable {A X Y : Type*} [MetricSpace X] [MetricSpace Y] [CompactSpace X]
  {f : A → Action X} {g : Extension f Y} {φ : A → ℂ → ℂ}
  {Ω O U V : Set ℂ} [CompactSpace U] {q : RegularSystem φ U V}
  {K D D' J P N n s l d b ℓ : ℕ} {η B δ : ℝ} {x y : Path A}
  {R : ℕ → ℂ → ℂ}

theorem PairTest.detect (h : PairTest g B N n s l x y)
    (dom : Neighborhood Ω O φ) (sub : O ⊆ U) (link : Bridge f q Ω K)
    (room : Room g D) (a : Ample K D J N) (hJ : 0 < J)
    (prop : ∀ i, Propagation.Reach O (φ i '' closure Ω) (closure Ω) P)
    (hp : 0 < P) (base : Base K P η B) (hℓ : 0 < ℓ)
    (length : spanLength n s (l+2) ≤ N)
    (runs : ∀ d, Allowed n s l d →
      Solution φ U V d x y (R d) ∧ ∀ z ∈ U, ‖R d z-z‖ ≤ tolerance J)
    (hb : Eligible n s l ℓ b) :
    ∃ z ∈ closure Ω, tolerance (η*(B^b*budget K N)) < ‖R (b+ℓ) z-z‖ := by
  by_contra! blocked
  have endAllowed := hb.right
  obtain ⟨i,hi,lo,up⟩ := hb
  let d := i*s+n
  let u := b+ℓ-d
  have hd : d < b := by unfold d; omega
  have hu : u ≤ 2*(b-d) := by unfold u d; omega
  have had : Allowed n s l d := .inr (.inr ⟨i,hi,le_rfl,by omega⟩)
  have same : block d u x = block d u y := by
    rw [Nat.succ_mul] at up
    exact spelling fun j hj ht => letter (h.guards i hi) hj
      (by unfold u d at ht; omega)
  obtain ⟨sol,limit⟩ := runs d had
  have small (z : ℂ) (hz : z ∈ O) : ‖R d z-z‖ ≤ 1 := by
    refine (limit z (sub hz)).trans ?_
    rw [tolerance_nat]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  have output (z : ℂ) (hz : z ∈ closure Ω) :
      ‖R (b+ℓ) z-z‖ ≤ tolerance ((P^u * demand B d N : ℕ) : ℝ) :=
    (blocked z hz).trans (tolerance_anti (base.motion_budget link.pos hp hd hu N))
  have j : Solution φ U V (d+u) x y (R (b+ℓ)) := by
    rw [show d+u=b+ℓ by unfold u; omega]
    exact (runs _ endAllowed).1
  have back := Solution.back q dom sub prop sol j small same output
  have near := link.read d x y _ (tolerance_pos _).le (fun z hz =>
    (sol.near_product q z (sub (dom.contains hz))).trans (back z hz))
  have bill := a.demand_lower hJ link.pos base.one (had.bounded.trans length)
  apply h.first.2 (i+1) (by omega) (by omega)
  unfold returns
  rw [show spanLength n s (i+1) = d by simp [spanLength,d,Nat.add_comm n]]
  apply room.branch
  · have hB := zero_lt_one.trans_le base.one
    exact near.trans (tolerance_anti (by
      have : 0 ≤ 2 * B^d * magnitude N^3 := by unfold magnitude; positivity
      linarith only [bill,this]))
  refine (mul_le_mul_of_nonneg_left near (by positivity)).trans ?_
  rw [tolerance_cost]
  exact tolerance_anti (by linarith only [bill])

end CutOverlaps.History
