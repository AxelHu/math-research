import CutOverlaps.PacketGainFreshPoint

/-! The outer map removed from the observations is a known word,
and so its inverse is paid only on the actual observation cell. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Cells Components TestGeometry Pressure Pressure.Interval
open CutOverlaps.History.Cylinder
open scoped Pointwise

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k c a : ℕ} {B : Type}

open Phase

theorem Source.seed_close (q : Source K) {t : ℝ} {x y : Path q.A}
    (same : y ∈ (q.atScale t).atPoint x) :
    dist (q.seed x) (q.seed y) ≤ period (PacketGain.precision t) := by
  rw [Subtype.dist_eq,Real.dist_eq]
  exact Phase.close ((location_at q.model _ _ _).mp same).symm

theorem Piece.seen {u : Piece G} {x y : unitInterval} {v : ℕ} {b : ℝ}
    (close : dist (u.act x) (u.act y) ≤ period v)
    (enough : (2:ℝ)^(u.length * symbolCost G) * period v < b) :
    dist x y < b :=
  (raw_charge u.value.property x y).trans_lt
    ((mul_le_mul_of_nonneg_left close (by positivity)).trans_lt enough)

namespace Stage

variable {I Y : Type} {s t j : ℕ} (f g : σ) (d : Piece G) (marks : Fin s → Piece G)

theorem fore_length (e : Shown s t j I Y) (early : t ≤ n) (late : j ≤ n)
    (cut : d.length ≤ n) (fixed : ∀ i, (marks i).length ≤ n) :
    (fore f g d marks e).length ≤ 4*n := by
  change (Clock.dial G f g t j e.2.2.1.1).length+d.length+(marks e.1).length ≤ _
  rw [Clock.dial_length]
  have := e.2.2.1.1.2.isLt
  have := fixed e.1
  omega

end Stage
end DistinctPressure.PacketGain
