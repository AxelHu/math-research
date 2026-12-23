import CutOverlaps.PlaceSelectLocateTrace
import CutOverlaps.PlaceSelectShieldFees

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Locate
open DistinctPressure DistinctPressure.PacketGain Localization

variable {x y z u : ℂ} {R h C a t r : ℝ} {j b v e : ℕ} {f : ℂ → ℂ}

variable {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {q : ℂ}
    [Fintype A] (d : Disks.Ground F K D I V i q)
    {U W H : List A}

local notation "run" => RealMultipliers.word φ

/-- The chart size, covering number and transfer loss are independent
of all word lengths. -/
structure Atlas (I V : Set ℂ) where
  b : ℕ
  J : ℕ
  K : ℕ
  centers : Finset ℂ
  positive : 0 < b
  charge : 0 < K
  unit : 32*period J ≤ 1
  diameter : diam V ≤ (2:ℝ)^b
  dense : ∀ x ∈ I, ∃ y ∈ centers, dist x y ≤ period J/2
  room : ∀ y ∈ centers, closedBall y (16*period J) ⊆ V
  pass : ∀ y ∈ centers, ∀ f : ℂ → ℂ, Zeros.Bounded V f ((2:ℝ)^b) →
    ∀ t : ℕ, 0 < t → (∃ z ∈ I, period t < ‖f z‖) →
      ∃ w, dist w y ≤ period J ∧ (2:ℝ)^b < (2:ℝ)^(K*t)*‖f w‖

include d in
theorem atlas : Nonempty (Atlas I V) := by
  obtain ⟨b,hb⟩ := Segment.to_dyadic (diam V)
  obtain ⟨c,hc,propagate⟩ := Shield.disk_transfer d.base.compact d.base.conn.isPreconnected
    d.base.conn.nonempty d.base.sys.inside (b+1)
  obtain ⟨J,hJ⟩ := (Ball.periods_zero.eventually (gt_mem_nhds (show 0 < d.h/32 by
    have := d.pos; positivity))).exists
  obtain ⟨Y,sub,fin,h⟩ := finite_approx_of_totallyBounded d.base.compact.totallyBounded
    (period J/2) (half_pos (period_pos _))
  let a := c*(J+1)
  refine ⟨b+1,J,(b+2)*a,fin.toFinset,Nat.succ_pos _,by unfold a; positivity,
    by linarith only [hJ,d.unit],hb.trans (pow_le_pow_right₀ (by norm_num)
      (Nat.le_succ _)),?_,?_,?_⟩
  · intro z hz
    obtain ⟨y,hy,near⟩ := Set.mem_iUnion₂.mp (h hz)
    exact ⟨y,fin.mem_toFinset.mpr hy,(mem_ball.mp near).le⟩
  · intro y hy
    exact (closedBall_subset_closedBall (by linarith only [hJ,d.pos])).trans
      (d.margin y (sub (fin.mem_toFinset.mp hy)))
  intro y hy f hf t ht peak
  obtain ⟨z,hz,big⟩ := peak
  have shows : ∃ w ∈ closedBall y (period J), period (a*t) < ‖f w‖ := by
    by_contra! small
    exact big.not_ge (propagate J t ht y (sub (fin.mem_toFinset.mp hy)) f hf small z hz)
  obtain ⟨w,hw,large⟩ := shows
  refine ⟨w,mem_closedBall.mp hw,?_⟩
  have pos : 0 < a*t := by unfold a; positivity
  have le : b+1+a*t ≤ (b+2)*(a*t) := by nlinarith
  calc
    _ = (2:ℝ)^(b+1+a*t)*period (a*t) := by
      rw [period,tolerance_cost,Nat.cast_add,tolerance,
        show -((↑(a*t:ℕ):ℝ)-(↑(b+1:ℕ)+↑(a*t:ℕ))) = ↑(b+1:ℕ) by ring,
        Real.rpow_natCast]
    _ < (2:ℝ)^(b+1+a*t)*‖f w‖ := mul_lt_mul_of_pos_left large (by positivity)
    _ ≤ _ := by
      rw [Nat.mul_assoc (b+2) a t]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) le) (norm_nonneg _)

end Locate

end CutOverlaps.History.Sets
