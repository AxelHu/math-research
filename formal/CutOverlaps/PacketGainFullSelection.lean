import CutOverlaps.PacketGainFullActual

/-! The relative precision of the row test and the required
number of independent packets are fixed before the packet
law or the exponent buffer is chosen. -/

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

open Probe
variable {s : ℝ} {J C₀ U₀ B₀ N₀ R₀ H₀ V₀ v : ℕ}
    (d : Distortion.Data G.map Line.segment) (a : Accuracy (ε/10) θ)
local notation "P" => (G.family.system.letters.card:ℝ)

def row_length (G : Generators σ) (W E : ℕ) :=
  ⌈((W:ℝ)+E)/(-Pressure.bits G.family.system.hi)⌉₊

theorem length_of_high (u : Piece G) (high : u.cost ≤ (W:ℝ)*n + C₀*(n:ℝ)) :
    u.length ≤ row_length G W C₀*n := by
  have le := u.cost_controls_length.trans high
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Nat.cast_nonneg _))
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ (neg_pos.mpr G.family.system.bits_hi_neg)).mpr
    (by linarith only [le])

structure Scheme (G : Generators σ) (K : Set unitInterval) (a : Accuracy (ε/10) θ)
    (H₀ M W : ℕ) where
  radius : ℝ
  ext : Extend G radius
  chart : Charts radius
  probe : ℕ
  starting : ℕ
  repeats : ℕ
  scale : ℕ
  schedule : Schedule chart 0 ((dimH K).toReal/2) (G.family.system.letters.card:ℝ) 0 probe starting repeats
  order : 0 < scale
  cap : (G.family.system.letters.card:ℝ) ≤ a.κ*scale
  early : H₀ ≤ scale
  wide : repeats ≤ (ε/10)/4*W
  cost : (M:ℝ)*scale ≤ (ε/10)/2*W
  pos : 0 < W

theorem select (an : ∀ i, AnalyticOnNhd ℝ (G.map i) Line.segment)
    (hd : 0 < (dimH K).toReal) (live : 0 < ε) (H₀ M : ℕ) :
    ∀ᶠ W : ℕ in atTop, Nonempty (Scheme G K a H₀ M W) := by
  obtain ⟨r,⟨ext⟩⟩ := Localization.extend an
  obtain ⟨chart⟩ := charts ext.pos
  obtain ⟨U,v,B,sch⟩ := schedule chart 0 (half_pos hd) P 0
  obtain ⟨L,hL,pay⟩ := precision_choice G a
  have inc : L ≤ L+H₀ := Nat.le_add_right _ _
  filter_upwards [eventually_many (by positivity : 0 < ε/10) B M (L+H₀)]
    with W ⟨pos,wide,bill⟩
  exact ⟨r,ext,chart,U,v,B,L+H₀,sch,hL.trans_le inc,
    pay.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr inc) a.room.le),
    Nat.le_add_left _ _,wide,bill,pos⟩

theorem sizes (S : Scheme G K a H₀ M W) (live : 0 < ε) (hz : 0 < ζ) (tiny : ζ < 1/20) (C₀ N₀ V₀ : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, n ≤ x →
      Sized S.chart d a S.starting W C₀ N₀ V₀ (row_length G W C₀)
        S.scale n ⌈x^2⌉₊ x ζ :=
  sizing _ d a S.schedule.positive (by positivity) hz tiny S.order S.cap _ _ _ _ _

end LongRow
end DistinctPressure.PacketGain
