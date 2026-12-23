import CutOverlaps.HistoryScanInverse
import CutOverlaps.ClockPacketCross

/-! Measure the clock at its zero argument. This convention
absorbs no distortion into the crossing inequalities. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sets.Scan
open Cells Dictionary Angles TestGeometry DistinctPressure.PacketGain Phase Components
variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}
    {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    {X Y Z : Type}

namespace Frame
open Disks
local notation "W" => RealMultipliers.word φ
variable {z x y d a τ : ℂ} {E α B t ε δ R S e : ℝ} {M : ℕ}

variable [Fintype A] (g : Ground F K D I V i r)
    {P Q B₀ O U V₀ : List A} {p : ℕ}

variable {c H u j : ℕ}

def size (φ : A → ℂ → ℂ) (O B₀ : List A) (r : ℂ) (p : ℕ) :=
  ‖deriv (RealMultipliers.word φ O) 0‖ * ‖r‖^p * ‖deriv (RealMultipliers.word φ B₀) 0‖

def depth (φ : A → ℂ → ℂ) (O B₀ : List A) (r : ℂ) (p : ℕ) :=
  bits (size φ O B₀ r p)

include g

theorem size_pos (O B₀ : List A) (p : ℕ) : 0 < size φ O B₀ r p :=
  mul_pos (mul_pos (g.large O g.center) (pow_pos g.base.pos _)) (g.large B₀ g.center)

theorem crossing (hit : Clock.crossing c H u j (depth φ O B₀ r p)) :
    period u ≤ period c * size φ O B₀ r p * period j ∧
    size φ O B₀ r p * period j ≤ (2:ℝ)^(c+H)*period u := by
  have h := Clock.cross_scale (le_refl _) hit
  rw [depth,allowance (size_pos g O B₀ p),←mul_div_assoc,div_mul_eq_mul_div,
    le_div_iff₀ (period_pos u),one_mul,div_mul_eq_mul_div,div_le_iff₀ (period_pos u)] at h
  exact h

variable (gap : Gap φ I O Q α B (period u))
    (hit : Clock.crossing c H u j (depth φ O B₀ r p))
include gap hit

theorem Gap.short (target : g.data.maximum*B*period c ≤ ε*‖r‖) :
    g.data.maximum*‖factor φ O r (p+1) (difference φ O Q 0)‖ ≤
      ε*period j*‖deriv (W B₀) 0‖ := by
  have pos := g.base.pos
  have h := g.large O g.center
  have z := zero_lt_one.trans_le g.data.large
  rw [factor,norm_div,norm_mul,norm_pow,pow_succ,←mul_div_assoc,div_le_iff₀ (by positivity)]
  have a := mul_le_mul_of_nonneg_left gap.high z.le
  have b := mul_le_mul_of_nonneg_left (crossing g hit).1
    (mul_nonneg z.le (nonneg_of_mul_nonneg_left ((norm_nonneg _).trans gap.high) (period_pos _)))
  have d := mul_le_mul_of_nonneg_right target (mul_pos (size_pos g O B₀ p) (period_pos j)).le
  unfold size at b d
  linarith only [a,b,d]

theorem Gap.long (ps : 0 ≤ S)
    (target : g.data.maximum*(2:ℝ)^(c+H) ≤ S*α) :
    g.data.maximum*period j*‖deriv (W B₀) 0‖ ≤
      S*‖factor φ O r (p+1) (difference φ O Q 0)‖ := by
  have pos := g.base.pos
  have h := g.large O g.center
  have z := zero_lt_one.trans_le g.data.large
  rw [factor,norm_div,norm_mul,norm_pow,pow_succ,←mul_div_assoc,le_div_iff₀ (by positivity)]
  have a := mul_le_mul_of_nonneg_left gap.low ps
  have b := mul_le_mul_of_nonneg_left (crossing g hit).2 z.le
  have d := mul_le_mul_of_nonneg_right target (period_pos u).le
  have f := mul_le_of_le_one_right
    (mul_pos z (mul_pos (size_pos g O B₀ p) (period_pos j))).le g.base.small.le
  unfold size at b f
  linarith only [a,b,d,f]

end Frame

end CutOverlaps.History.Sets.Scan
