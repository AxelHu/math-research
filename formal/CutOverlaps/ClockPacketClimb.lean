import CutOverlaps.ClockPacketDistinguish

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
open Filter Cells Angles Dictionary TestGeometry
namespace DistinctPressure.PacketGain.Clock

open Components Phase Pressure Pressure.Interval History.Cylinder
open scoped Classical

variable {σ : Type*} [Fintype σ] [Nonempty σ] {G : Generators σ}
    {K : Set unitInterval} {q : Source K} {r : Original G q}
    {f g : σ} {s h m d : ℕ} {x y : ℝ}

variable {l L : ℕ} {e γ β : ℝ} {P Q : Piece G}

variable {k t v j n b a w : ℕ} {B : ℝ} {z : Fin d → ℝ} {u : ℝ}

variable {c N L₀ : ℕ} {T : Set (Path q.A)} {η : ℝ}

theorem Focus.climb {F i₀ i₁ D : ℕ} {θ : ℝ} (focus : Focus r z B u β m b F)
    (size : ∀ i, n ≤ (r.piece i).length) (loc : ∀ i, z i ∈ Line.segment)
    (acc : Accurate G z B (t*n) w) (coarse : Band q (k+t) i₀ i₁ T)
    (room : i₁ + F ≤ v) (enough : w + F ≤ L) (scale : v+D*(b+a) ≤ w)
    (fine : B*period (b+a) ≤ u/8) (pb : 0 < β) (ub : β ≤ 1)
    (bad : q.paths.real Tᶜ ≤ θ) (j : ℕ) :
    entropy q.paths univ (tier q k t j z (v+D*(b+a))) (tier q k t j z v) ≤
      D * baseCost d (b+a) a θ + multiplier d (b+a) β *
        cmi q.paths (words q.A (k+t)) (view q (k+t) m L) (start q k t j) := by
  let Y := fun i => tier q k t j z (v+i*(b+a))
  have h := screened_price (μ := q.paths) (O := view q (k+t) m L) (b := b) (a := a)
    (v := v) Y D (fun i => inspected q k t j z _) (fun i => tier_known q k t j z _)
    pb ub coarse.meas bad
  have steps (i : ℕ) (hi : i < D) :
      Distinguishes q.paths (view q (k+t) m L) (Y i) (Y (i+1))
        T (samples q (k+t) z) (v+i*(b+a)+b) β := by
    have gap := Nat.add_le_add_left (Nat.mul_le_mul_right (b+a) (show i+1 ≤ D from hi)) v
    rw [Nat.succ_mul,←Nat.add_assoc] at gap
    dsimp only [Y]
    rw [Nat.succ_mul,←Nat.add_assoc]
    exact focus.step size loc acc coarse (by omega) (by omega) (gap.trans scale) fine
  simpa only [Y,Nat.zero_mul,Nat.add_zero] using h steps

theorem total_cost {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X Y Z : Cells Ω) :
    entropy μ univ X (blank _) ≤ entropy μ univ Z (blank _) +
      entropy μ univ Y Z + entropy μ univ X Y := by
  have high := Shared.signal μ X (blank _) Y
  have low := Shared.signal μ Y (blank _) Z
  rw [pair_unit,add_comm] at high low
  exact high.trans (add_le_add low le_rfl)

end DistinctPressure.PacketGain.Clock
