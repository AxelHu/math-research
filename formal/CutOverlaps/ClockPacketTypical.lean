import CutOverlaps.ClockPacketIncrement
import CutOverlaps.ClockPacketOriginal

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
open Filter Cells Angles Dictionary TestGeometry
namespace DistinctPressure.PacketGain.Clock

variable {K : Set unitInterval} {q : Source K} {n A l : ℕ} {ρ D θ : ℝ}

structure Regime (D ρ θ : ℝ) (A l n : ℕ) : Prop where
  pos : 0 < θ
  small : 6*θ ≤ ρ
  rows : 0 < l
  size : 0 < n
  slack : D+1 ≤ θ*n
  spread : (A:ℝ)^2 ≤ θ^3*l

def Wide (q : Source K) (A n : ℕ) (ρ : ℝ) : Prop :=
  ρ*n ≤ width q ∧ width q ≤ A*n

def Typical (q : Source K) (l v n : ℕ) (θ : ℝ) : Prop :=
  ∃ (d : ℕ) (T : Set (Path q.A)),
    d ≤ 3*θ*l*n ∧ d+d ≤ v ∧ 0 < d ∧
    Band q l (v-d) (v+d) T ∧ q.paths.real Tᶜ ≤ θ

variable (p : Costs q D (2*ρ*n) (A*n)) (r : Regime D ρ θ A l n)
include p r

theorem Costs.wide : Wide q A n ρ := by
  have h := p.expectation
  have s : 1 ≤ ρ*n := by
    have hh := mul_le_mul_of_nonneg_right r.small (Nat.cast_nonneg (α := ℝ) n)
    linarith only [hh,r.slack,p.nonneg]
  constructor
  · linarith only [h.1,(width_gap q).2,s]
  have v : (width q:ℝ) ≤ A*n := (sub_nonneg.mp (width_gap q).1).trans h.2
  exact_mod_cast v

theorem Costs.typical : Typical q l (l*width q) n θ := by
  let s := θ*l*n
  have h : 1 ≤ s := by
    have pos : 1 ≤ θ*n := by linarith only [r.slack,p.nonneg]
    have scale : 1 ≤ (l:ℝ) := by exact_mod_cast r.rows
    exact le_trans (one_le_mul_of_one_le_of_one_le pos scale) (by unfold s; exact le_of_eq (by ring))
  have ss : 0 < s := zero_lt_one.trans_le h
  let d := ⌈2*s⌉₊
  have low : 2*s ≤ d := Nat.le_ceil _
  have top : (d:ℝ) ≤ 3*s := by
    unfold d
    linarith only [h,Nat.ceil_lt_add_one (by positivity : 0 ≤ 2*s)]
  have pd : 0 < d := Nat.cast_pos (α := ℝ) |>.mp ((by positivity : 0 < 2*s).trans_le low)
  have gap : 2*(d:ℝ) ≤ l*(width q:ℝ) := by
    have le := mul_le_mul_of_nonneg_right r.small (Nat.cast_nonneg (α := ℝ) n)
    have w := mul_le_mul_of_nonneg_left (le.trans (p.wide r).1) (Nat.cast_nonneg (α := ℝ) l)
    unfold s at top
    linarith only [top,w]
  have small : d + d ≤ l*width q := by rw [←two_mul]; exact_mod_cast gap
  have rare := mul_le_mul_of_nonneg_right r.spread
    (show 0 ≤ (l:ℝ)*n^2 by positivity)
  have err : l*(D+1) ≤ s := by
    unfold s
    linarith only [mul_le_mul_of_nonneg_left r.slack (Nat.cast_nonneg (α := ℝ) l)]
  obtain ⟨T,band,price⟩ := p.band (l := l) (a := l*width q-d) (b := l*width q+d)
    (β := θ) ss (by unfold s; linarith only [rare])
    (by rw [Nat.cast_sub (by omega),Nat.cast_mul]; linarith only [low,err])
    (by rw [Nat.cast_add,Nat.cast_mul]; linarith only [low,err])
  refine ⟨d,T,?_,small,pd,band,price⟩
  unfold s at top
  linarith only [top]

end DistinctPressure.PacketGain.Clock
