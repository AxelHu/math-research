import CutOverlaps.PacketGainAnchor
import CutOverlaps.PacketGainSlopes

/-! Recovering the old packet contribution from one anchor.
As soon as the report exponent per old packet exceeds the Lyapunov
exponent, its information reaches m I up to a sublinear loss.
The estimate is uniform over all anchors and all report partitions. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Cells Line Components

variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    [Nonempty A] {f : A → ℝ → ℝ}
    (r : Realized f Line.segment Unit) (p : Process A)

open Phase

open Filter

theorem recover_old (sys : Interval f) {C : ℕ} (fast : r.observation.lyapunov p < C)
    {ε : ℝ} (positive : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ z ∈ Line.segment, ∀ R : Cells (Path A),
      (∀ x y, y ∈ R.atPoint x →
        dist (composeMaps f m x z) (composeMaps f m y z) ≤ period (C*m)) →
      m * r.observation.projectionEntropy p ≤ entropyOf p R + ε*m := by
  let s := r.observation
  obtain ⟨d⟩ := distortion r sys
  have live : Line.segment.Nonempty := ⟨0,origin⟩
  have pos := s.lyapunov_positive d live r.contains p
  by_cases small : s.projectionEntropy p ≤ ε
  · refine Eventually.of_forall fun m z _ R _ => ?_
    rw [mul_comm ε]
    exact (mul_le_mul_of_nonneg_left small (Nat.cast_nonneg _)).trans
      (le_add_of_nonneg_left (entropy_nonneg p.law MeasurableSet.univ _ _))
  obtain ⟨a,b,t,η,pa,ab,bc,pt,pe,ratio,gap⟩ := slopes pos
    (sub_pos.mpr (not_le.mp small)) (sub_lt_self _ positive)
  obtain ⟨B,mB,rare,K,good⟩ := uniform_anchor r p d bc pe
  obtain ⟨v₀,entropy_low⟩ := eventually_atTop.1 (s.grid_lower d live r.contains p ratio)
  obtain ⟨j,big⟩ := pow_unbounded_of_one_lt s.coding.bound (by norm_num : (1:ℝ) < 2)
  filter_upwards [horizon pa ab (bc.trans fast) pt gap v₀ K
    (1 + Presentation.listCost Unit + η*((j:ℝ)+3))] with m h
  intro z hz R known
  obtain ⟨v,ready,enough,room,pay⟩ := h
  have price := anchor_grid r p big mB R (fun x => composeMaps f m x z)
    (fun x y hy => (known x y hy).trans (TestGeometry.mesh_mono enough))
    (fun w hw => good m v room w hw z hz)
  have fee := mul_le_mul_of_nonneg_right rare (show 0 ≤ (j:ℝ)+v+3 by positivity)
  dsimp only [s] at pay entropy_low
  linarith only [price,fee,pay,entropy_low v ready]

theorem recover_records (ν : Measure A) [IsProbabilityMeasure ν]
    (sys : Interval f) {C : ℕ} (fast : exponent f (bernoulli ν) < C)
    {ε : ℝ} (positive : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ z ∈ Line.segment, ∀ R : Cells (Path A),
      (∀ x y, y ∈ R.atPoint x →
        dist (composeMaps f m x z) (composeMaps f m y z) ≤ period (C*m)) →
      (seen r).pointInfo (bernoulli ν) m ≤ entropyOf (bernoulli ν) R + ε*m := by
  rw [exponent_eq ν r] at fast
  filter_upwards [recover_old r (bernoulli ν) sys fast positive] with m hm
  rw [prefix_info]
  exact hm

end DistinctPressure.PacketGain
