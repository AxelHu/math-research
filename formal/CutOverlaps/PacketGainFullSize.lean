import CutOverlaps.PacketGainFullBudget

/-! All size conditions for the terminal entropy comparison
are eventually uniform over real x above n. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps Filter
namespace DistinctPressure.PacketGain
open Cells Components TestGeometry Pressure Pressure.Interval
open Phase Probe Decision Angles CollisionSum

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k l j : ℕ} {X D : Type}

namespace LongRow

open Localization
variable {ε θ ζ x p A U : ℝ} {W M B F L R N V : ℕ}

variable {s : ℝ} {v E : ℕ} (chart : Charts s)
    (d : Distortion.Data G.map Line.segment) (a : Accuracy ε θ)

local notation "P" => (G.family.system.letters.card:ℝ)
local notation "T" => ((2:ℝ)*R*symbolCost G)

structure Sized (v W E F V R L n k : ℕ) (x ζ : ℝ) : Prop where
  long : 0 < n
  live : 0 < k
  ample : F*W ≤ k
  many : 1 ≤ ε/4*k
  law : 4*E ≤ k
  wide : (2+2*ζ)*x ≤ Defect.resolution (n*k) 0/4
  budget : Fits d a (2*d.maximum) V L (n*k)
  sat : Saturated chart ((2:ℝ)*R*symbolCost G*(n*k:ℕ)) (P*(n*k:ℕ))
    (Pressure.bits (2*d.maximum)) (v*(n*k)) k (V*L*(n*k)) (L*(n*k)) x ζ

theorem sizing (pos : 0 < v) (live : 0 < ε) (hz : 0 < ζ) (tiny : ζ < 1/20)
    (large : 0 < L) (cap : P ≤ a.κ*L) (W E F V R : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, n ≤ x →
      Sized chart d a v W E F V R L n ⌈x^2⌉₊ x ζ := by
  have two : 0 ≤ 2*d.maximum := by linarith only [d.large]
  obtain ⟨n₀,h⟩ := eventually_atTop.mp (fits d a two large cap V)
  filter_upwards [eventually_ge_atTop n₀,eventually_gt_atTop 1,
    eventually_ge_atTop (F*W),eventually_ge_atTop (4*E),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1/(ε/4))),
    eventually_saturated chart pos P (Pressure.bits (2*d.maximum))
      ((2:ℝ)*R*symbolCost G) L (V*L) hz tiny] with n ready big amount mass price covered

  intro x hx
  have hx' : 1 ≤ x := (show (1:ℝ) ≤ n by exact_mod_cast big.le).trans hx
  have step : n ≤ ⌈x^2⌉₊ := by
    apply Nat.cast_le (α := ℝ) |>.mp
    refine hx.trans ((le_self_pow₀ hx' (by decide : (2:ℕ) ≠ 0)).trans (Nat.le_ceil _))
  have long : 0 < n := by omega
  have plenty := long.trans_le step
  exact ⟨long,plenty,amount.trans step,(div_le_iff₀' (by positivity)).mp
    (price.trans (Nat.cast_le.mpr step)),mass.trans step,(covered x hx).1,
    h _ (ready.trans (Nat.le_mul_of_pos_right _ plenty)),(covered x hx).2⟩

end LongRow
end DistinctPressure.PacketGain
