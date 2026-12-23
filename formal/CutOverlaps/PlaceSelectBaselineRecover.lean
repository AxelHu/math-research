import CutOverlaps.PlaceSelectBaselineGrid

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Pack
open Cells DistinctPressure.PacketGain

variable (q : Pack A) variable {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    [Fintype A] (p : Normal F K D I V i r)

local notation "s" => Realized.observation (q.model p)
local notation "P" => Line.bernoulli q.ν

/-- A single anchor at any rate above the Lyapunov exponent suffices for
the old information, uniformly in the anchor and the finite report. -/
theorem recover {C : ℕ} (fast : q.chi φ < C) {ε : ℝ} (positive : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ z ∈ I, ∀ R : Cells (Path q.R),
      (∀ x y, y ∈ R.atPoint x →
        dist (composeMaps (q.map φ) m x z) (composeMaps (q.map φ) m y z) ≤ period (C*m)) →
      m * q.limit p ≤ entropyOf P R + ε*m := by
  letI : CompactSpace I := isCompact_iff_compactSpace.mp p.compact
  obtain ⟨d⟩ := q.distortion p
  have pos := (s).lyapunov_positive d p.conn.nonempty (q.model p).contains P
  rw [Pack.chi,q.speed_eq p] at fast
  change (s).lyapunov P < C at fast
  rw [q.projected p]
  by_cases small : (s).projectionEntropy P ≤ ε
  · refine Eventually.of_forall fun m z _ R _ => ?_
    rw [mul_comm ε]
    exact (mul_le_mul_of_nonneg_left small (Nat.cast_nonneg _)).trans
      (le_add_of_nonneg_left (entropy_nonneg (P).law MeasurableSet.univ _ _))
  obtain ⟨a,b,t,η,pa,ab,bc,pt,pe,ratio,gap⟩ := slopes pos
    (sub_pos.mpr (not_le.mp small)) (sub_lt_self _ positive)
  obtain ⟨B,mB,rare,K,good⟩ := q.anchors p d bc (half_pos pe)
  obtain ⟨v₀,entropy_low⟩ := eventually_atTop.1 ((s).grid_lower d p.conn.nonempty
    (q.model p).contains P ratio)
  obtain ⟨j,big⟩ := pow_unbounded_of_one_lt (s).coding.bound (by norm_num : (1:ℝ) < 2)
  filter_upwards [horizon pa ab (bc.trans fast) pt gap v₀ K
    (1 + Presentation.listCost Bool + η*((j:ℝ)+3))] with m h
  intro z hz R known
  obtain ⟨v,ready,enough,room,pay⟩ := h
  have price := q.anchor_read p big mB R (fun x => composeMaps (q.map φ) m x z)
    (fun x y hy => (known x y hy).trans (TestGeometry.mesh_mono enough))
    (fun w hw => good m v room w hw z hz)
  have fee := mul_le_mul_of_nonneg_right rare (show 0 ≤ 2*((j:ℝ)+v+3) by positivity)
  linarith only [price,fee,pay,entropy_low v ready]

universe v

theorem recover_price {C : ℕ} (fast : q.chi φ < C) {ε : ℝ} (positive : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ z ∈ I, ∀ {Y : Type v} (u : Word q.R m → Y),
      (∀ x y, u x = u y →
        dist (RealMultipliers.word φ (q.row x) z)
          (RealMultipliers.word φ (q.row y) z) ≤ period (C*m)) →
      m * q.limit p ≤ Dictionary.price (q.roll m) u + ε*m := by
  filter_upwards [q.recover p fast positive] with m known
  intro z hz Y u report
  let R := (Dictionary.label u).read (measurable_block 0 m)
  have h : entropyOf P R = Dictionary.price (q.roll m) u := by
    have eq := read_entropy (measurable_block 0 m) q.paths (Dictionary.label u) (blank _)
    rw [(q.roll_map m).map_eq] at eq
    rw [entropyOf,show trivialCells q.R = blank _ from Cells.ext (fun z => (blank_at z).symm)]
    exact eq
  rw [← h]
  refine known z hz R ?_
  intro x y hy
  have eq : u (block 0 m y) = u (block 0 m x) := hy
  simpa only [q.row_path] using report _ _ eq.symm

end Pack

end CutOverlaps.History.Sets
