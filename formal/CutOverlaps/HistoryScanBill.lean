import CutOverlaps.HistoryScanBudget
import CutOverlaps.ClockPacketReserve

/-! Absorb the bounded diameter of the complex support in
the same reserve as the short suffix, clock and tier costs. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sets.Scan
open Cells Dictionary Angles TestGeometry DistinctPressure.PacketGain Phase Components
variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}
    {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    {X Y Z : Type}

variable {P C a b d l₀ F₀ H J s m₀ v t : ℕ} {β θ τ S σ₀ : ℝ}
open Clock (Reserve entryFee unitFee)

theorem front_cost (pos : 0 ≤ θ) (small : θ ≤ 1) (one : 1 ≤ θ*S)
    (base : (J:ℝ)+5 ≤ θ*S) (cap : (v+s+H:ℕ) ≤ (P:ℝ)*S)
    (loss : (s:ℝ) ≤ 3*θ*S) (extra : H ≤ θ*S) (rare : σ₀ ≤ θ) :
    ((J:ℝ)+2*s+H+4)*d + (1+σ₀*((J:ℝ)+(v+s+H:ℕ)+2)*d) ≤
      entryFee P d * θ*S := by
  have pn : 0 < S := pos_of_mul_pos_right (zero_lt_one.trans_le one) pos
  have plus : 0 ≤ (P:ℝ)*θ*S := by positivity
  have first : (J:ℝ)+2*s+H+4 ≤ 8*θ*S := by linarith only [base,loss,extra]
  have second : σ₀*((J:ℝ)+(v+s+H:ℕ)+2) ≤ θ*((P:ℝ)+1)*S := by
    refine (mul_le_mul_of_nonneg_right rare (by positivity : 0 ≤ (J:ℝ)+(v+s+H:ℕ)+2)).trans ?_
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ pos
    linarith only [cap,base,mul_le_mul_of_nonneg_right small pn.le]
  have sum : ((J:ℝ)+2*s+H+4)+σ₀*((J:ℝ)+(v+s+H:ℕ)+2) ≤ ((P:ℝ)*2+16)*θ*S := by
    linarith only [first,second,plus,one]
  unfold entryFee
  linarith only [one,mul_le_mul_of_nonneg_right sum (Nat.cast_nonneg (α := ℝ) d)]

def reserveIndex (P : ℕ) := 2*P+4

theorem fee_cost (pos : 0 < θ) (small : θ ≤ 1)
    (base : (J:ℝ)+5 ≤ θ*n) (long : 0 < l) (cap : v ≤ P*l*n) :
    fee J l v n θ ≤ ((reserveIndex P:ℝ)+6)*θ*(l*(n:ℝ)) := by
  refine (fee_upper pos.le small base long cap).trans_eq ?_
  unfold reserveIndex
  push_cast
  ring

end CutOverlaps.History.Sets.Scan
