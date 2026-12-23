import CutOverlaps.HistoryScanConcentration

/-! The loss window can be chosen in the same finite regime
as for real intervals. The maps now act on I in the plane. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sets.Scan
open Cells Dictionary Angles TestGeometry DistinctPressure.PacketGain Phase Components
variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}
    {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A}
    {X Y Z : Type}

variable {q : Pack A} {ρ d₀ θ : ℝ} {a : ℕ}

def Wide (q : Pack A) (φ : A → ℂ → ℂ) (a n : ℕ) (ρ : ℝ) : Prop :=
  ρ*n ≤ width q φ ∧ width q φ ≤ a*n

def Typical (q : Pack A) (φ : A → ℂ → ℂ) (I : Set ℂ) (l v n : ℕ) (θ : ℝ) : Prop :=
  ∃ (d : ℕ) (T : Set (Path q.R)),
    d ≤ 3*θ*l*n ∧ d+d ≤ v ∧ 0 < d ∧
    Band q φ I l (v-d) (v+d) T ∧ q.paths.real Tᶜ ≤ θ

variable (p : Costs q φ I d₀ (2*ρ*n) (a*n)) (r : Clock.Regime d₀ ρ θ a l n)
include p r

theorem Costs.wide : Wide q φ a n ρ := by
  have h := p.expectation
  have s : 1 ≤ ρ*n := by
    have hh := mul_le_mul_of_nonneg_right r.small (Nat.cast_nonneg (α := ℝ) n)
    linarith only [hh,r.slack,p.nonneg]
  constructor
  · linarith only [h.1,p.width_gap.2,s]
  have v : (width q φ:ℝ) ≤ a*n := (sub_nonneg.mp p.width_gap.1).trans h.2
  exact_mod_cast v

theorem Costs.typical : Typical q φ I l (l*width q φ) n θ := by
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
  have gap : 2*(d:ℝ) ≤ l*(width q φ:ℝ) := by
    have le := mul_le_mul_of_nonneg_right r.small (Nat.cast_nonneg (α := ℝ) n)
    have w := mul_le_mul_of_nonneg_left (le.trans (p.wide r).1) (Nat.cast_nonneg (α := ℝ) l)
    unfold s at top
    linarith only [top,w]
  have small : d + d ≤ l*width q φ := by rw [←two_mul]; exact_mod_cast gap
  have rare := mul_le_mul_of_nonneg_right r.spread
    (show 0 ≤ (l:ℝ)*n^2 by positivity)
  have err : l*(d₀+1) ≤ s := by
    unfold s
    linarith only [mul_le_mul_of_nonneg_left r.slack (Nat.cast_nonneg (α := ℝ) l)]
  obtain ⟨T,band,price⟩ := p.band (l := l) (a := l*width q φ-d) (b := l*width q φ+d)
    (β := θ) ss (by unfold s; linarith only [rare])
    (by rw [Nat.cast_sub (by omega),Nat.cast_mul]; linarith only [low,err])
    (by rw [Nat.cast_add,Nat.cast_mul]; linarith only [low,err])
  refine ⟨d,T,?_,small,pd,band,price⟩
  unfold s at top
  linarith only [top]


end CutOverlaps.History.Sets.Scan
