import CutOverlaps.PacketGainSampleLengths

/-! An outer word of the prescribed size. The fixed additive
allowance is independent of the subsequently chosen row tolerance. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Cells Components TestGeometry Pressure Pressure.Interval
open CutOverlaps.History.Cylinder
open scoped Pointwise

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k c a : ℕ} {B : Type}

open Filter
namespace Stage


variable {s : ℕ} [NeZero s] {θ τ : ℝ} {f g : σ}
    {p : ℕ → LipEnd unitInterval → ℝ}
    (analytic : ∀ i, AnalyticOnNhd ℝ (G.map i) unitInterval)
    (h : Invariant G K) (valid : ∀ n, G.family.system.Target n (p n))
    (marks : Fin s → Piece G)

def simple (G : Generators σ) (f g : σ) (marks : Fin s → Piece G) (t : ℕ) : OneSegment G :=
  onePacket (Clock.dialLaw t t) (anchor G f t) marks (Clock.dial G f g t t)

theorem outer_bound (pos : 0 < θ) (f g : σ) :
    ∀ᶠ n : ℕ in atTop, ∀ e,
      ((simple G f g marks (portion (θ/4) n)).length e:ℝ) +
        (simple G f g marks (portion (θ/4) n)).k ≤ 3*θ*n + Real.sqrt n + 0 := by
  obtain ⟨B,short⟩ := Set.finite_range (fun i => (marks i).length) |>.bddAbove
  filter_upwards [negligible pos (4+B)] with n large
  intro e
  let t := portion (θ/4) n
  change (( (Clock.dial G f g t t e.2).length + t + (marks e.1).length : ℕ) : ℝ) + t ≤ _
  rw [Clock.dial_length]
  push_cast
  have le : (e.2.2.val:ℝ) ≤ t := by exact_mod_cast Nat.le_of_lt_succ e.2.2.isLt
  have bound : ((marks e.1).length:ℝ) ≤ B := by exact_mod_cast short (Set.mem_range_self e.1)
  have time : (t:ℝ) ≤ θ/4*n+1 := portion_size (by positivity) n
  linarith only [le,bound,time,large,Real.sqrt_nonneg (n:ℝ),
    mul_nonneg pos.le (Nat.cast_nonneg n)]

theorem one_length {t : ℕ} (f g : σ) (small : t ≤ n) (z : Clock.Dial t t) :
    (Clock.dial G f g t t z).length ≤ 2*n := by
  rw [Clock.dial_length]
  have := z.2.isLt
  omega

end Stage
end DistinctPressure.PacketGain
