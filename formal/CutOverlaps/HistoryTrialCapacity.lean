import CutOverlaps.HistoryTrialSample
import CutOverlaps.HistoryStageReuseReady

/-! The bounds on the original lengths and on recorded information are
chosen before the right-to-left tests, independently of n and c. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts DistinctPressure
open DistinctPressure.PacketGain Pressure Pressure.Interval
open scoped Classical
namespace CutOverlaps.History.Trial
open Cells Phase Tail Assembly
variable {σ : Type*} [Fintype σ] [Nonempty σ] {G : Generators σ} {K : Set unitInterval}
    {A B J₀ n m : ℕ} {ε ζ κ : ℝ} {D : Distortion.Data G.map Line.segment}

open Cylinder

theorem copies_bound (o : Source K) {b : ℕ} (hb : 0 < (b:ℝ)) :
    ∀ᶠ n : ℕ in atTop, o.data.copies b n ≤ (b+1)*n := by
  filter_upwards [eventually_ge_atTop o.data.slots] with n large
  have upper := o.data.slots_upper hb.le large
  rw [Nat.cast_mul] at upper
  have one : (1:ℝ) ≤ o.data.slots := by exact_mod_cast o.data.slots_pos
  exact_mod_cast (le_mul_of_one_le_right
    (Nat.cast_nonneg (o.data.copies (b:ℝ) n)) one).trans upper

namespace Plan
variable (u : Plan D K A B J₀ ε)

def recordCost (G : Generators σ) (ε : ℝ) (b : ℕ) :=
  ε/4+(1+letterCost G)*b

structure Capacity (u : Plan D K A B J₀ ε) (o : Source K) (b N : ℕ) : Prop where
  live : 0 < N
  head : (1:ℝ)+1 ≤ b
  mid : u.reserve/(-Pressure.bits G.family.system.hi) + 1 ≤ b
  old : (B:ℝ)*A + 1 ≤ b
  total : u.limit+(B:ℝ)*A ≤ N
  budget : 1+recordCost G ε b+Cylinder.count o.A*B+letterCost G ≤ N

theorem capacity (o : Source K) : ∃ b N : ℕ, u.Capacity o b N := by
  have grow := tendsto_natCast_atTop_atTop (R := ℝ)
  obtain ⟨b,head,mid,old⟩ := ((grow.eventually (eventually_ge_atTop (1+1))).and
    ((grow.eventually (eventually_ge_atTop
      (u.reserve/(-Pressure.bits G.family.system.hi)+1))).and
      (grow.eventually (eventually_ge_atTop ((B:ℝ)*A+1))))).exists
  obtain ⟨N,live,total,budget⟩ := ((eventually_gt_atTop 0).and
    ((grow.eventually (eventually_ge_atTop (u.limit+(B:ℝ)*A))).and
      (grow.eventually (eventually_ge_atTop
        (1+recordCost G ε b+Cylinder.count o.A*B+letterCost G))))).exists
  exact ⟨b,N,live,head,mid,old,total,budget⟩

theorem select {o : Source K} (r : Original G o)
    (analytic : ∀ i, AnalyticOnNhd ℝ (G.map i) unitInterval)
    (moves : ¬ ∃ x ∈ unitInterval, ∀ i, G.map i x = x)
    (np : ¬ Markers.Projective G.map) (f : σ) (c : ℕ) :
    ∃ b N : ℕ, u.Capacity o b N ∧
      ∃ s : ℕ, ∃ _ : NeZero s, ∃ marks : Fin s → Piece G, ∃ F : ℕ,
        ∀ᶠ n in atTop, ThreeTests r analytic (anchor G f (Stage.portion ε n))
          marks n c b B N F (recordCost G ε b) ε := by
  obtain ⟨b,N,h⟩ := u.capacity o
  obtain ⟨s,hs,available⟩ := ((eventually_gt_atTop 0).and
    (reuse_selection r analytic moves np f (Stage.portion_growth u.pos)
      u.pos (recordCost G ε b) B)).exists
  letI : NeZero s := ⟨hs.ne'⟩
  obtain ⟨ℓ,marks,_,test⟩ := (available c b).exists
  exact ⟨b,N,h,s,inferInstance,fun i => ⟨ℓ+1,marks i⟩,test N⟩

end Plan

end CutOverlaps.History.Trial
