import CutOverlaps.HistoryScanStep

/-! Apply the entropy estimate for a nested sequence of
finite measurements with a common observation. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sets.Scan
open Cells Dictionary Angles TestGeometry DistinctPressure.PacketGain Phase Components
variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}
    {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    {X Y Z : Type}

open Disks Newton
variable {d v w j t H : ℕ} {z : Fin d → ℂ} {B : ℝ}
local notation "W" => RealMultipliers.word φ

variable {q : Pack A} {L h a b : ℕ} {e β : ℝ} {x y : Path q.R}

variable {T : Set (Path q.R)}

theorem Focus.climb [Fintype A] (p : Normal F K D I V i r) {i₀ i₁ E : ℕ} {θ : ℝ} (focus : Focus q φ I z B e β m H)
    (size : ∀ i, n ≤ (q.word i).length)
    (acc : Accurate φ I z B (t*n) w) (coarse : Band q φ I (k+t) i₀ i₁ T)
    (room : i₁ + H ≤ v) (enough : w + H ≤ L) (scale : v+E*(b+a) ≤ w)
    (fine : B*period a ≤ e) (pos : 0 < B) (pb : 0 < β) (ub : β ≤ 1)
    (bad : q.paths.real Tᶜ ≤ θ) (j : ℕ) :
    entropy q.paths univ (tier q φ k t j z (v+E*(b+a))) (tier q φ k t j z v) ≤
      E * Clock.baseCost (2*d) (b+a) a θ + Clock.multiplier (2*d) (b+a) β *
        cmi q.paths (CutOverlaps.words q.R (k+t)) (view q p (k+t) m L) (start q φ k t j) := by
  let Y := fun i => tier q φ k t j z (v+i*(b+a))
  have h := Clock.screened_price (μ := q.paths) (O := view q p (k+t) m L) (b := b) (a := a)
    (v := v) Y E (fun i => inspected q φ k t j z _) (fun i => tier_known q φ k t j z _)
    pb ub coarse.meas bad
  have steps (i : ℕ) (hi : i < E) :
      Clock.Distinguishes q.paths (view q p (k+t) m L) (Y i) (Y (i+1))
        T (samples q φ (k+t) z) (v+i*(b+a)+b) β := by
    have gap := Nat.add_le_add_left (Nat.mul_le_mul_right (b+a) (show i+1 ≤ E from hi)) v
    rw [Nat.succ_mul,←Nat.add_assoc] at gap
    dsimp only [Y]
    rw [Nat.succ_mul i (b+a),←Nat.add_assoc v (i*(b+a)) _]
    exact focus.step p size acc coarse (by omega) (by omega) (gap.trans scale) pos fine
  simpa only [Y,Nat.zero_mul,Nat.add_zero] using h steps

end CutOverlaps.History.Sets.Scan
