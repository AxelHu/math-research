import CutOverlaps.PacketGainSplitPacket

/-! The two metric tests, directly on the padded images. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Cells Phase Components TestGeometry Pressure Pressure.Interval
open scoped Pointwise

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k c a : ℕ} {B : Type}

namespace ThreeSegment
open Guarding
open SlotLaw Line CollisionSum
variable {o : Source K} {w : LipEnd unitInterval → ℝ}
    (s : ThreeSegment G) (r : Original G o)
    (analytic : ∀ i, AnalyticOnNhd ℝ (G.map i) unitInterval)
    (h : Invariant G K) (law : G.family.system.Target n w)
    (hn : 0 < n) (hm : 0 < m)
variable {S : SlotLaw G} (t : Template S o r)
local notation "P" => (G.family.system.letters.card:ℝ)

theorem tested_close {x : ℝ} {b c : Scale.Support G.family.system n} :
    letI := targetMetric G analytic s.d n
    Scale.part (P^n) x b = Scale.part (P^n) x c →
      ∀ z, dist ((s.tested b).act z) ((s.tested c).act z) ≤ tolerance (Scale.resolution x) := by
  letI := targetMetric G analytic s.d n
  intro eq z
  have pos : 0 < P := Nat.cast_pos.mpr G.family.system.nonempty.card_pos
  exact (uniform_distance G analytic s.d b c (tolerance_pos _).le).mp
    (Scale.part_diameter (pow_pos pos n) (Scale.support_card _ _) eq) z

theorem tested_apart {x : ℝ} {b c : Scale.Support G.family.system n} {u : ℕ} :
    letI := targetMetric G analytic s.d n
    2*period u ≤ (P^n)⁻¹ * tolerance (Scale.resolution (2*x)) →
    Scale.part (P^n) (2*x) c ≠ Scale.part (P^n) (2*x) b →
      ∃ z, 2*period u < dist ((s.tested b).act z) ((s.tested c).act z) := by
  letI := targetMetric G analytic s.d n
  intro sep ne
  by_contra! same
  have no := Scale.part_separation (Ne.symm ne)
  apply no.not_ge
  apply ((uniform_distance G analytic s.d b c (mul_nonneg (by norm_num)
    (period_pos u).le)).mpr same).trans
  rwa [Scale.radius,div_eq_inv_mul]

end ThreeSegment
end DistinctPressure.PacketGain
