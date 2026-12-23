import CutOverlaps.HistoryProfileScale

/-! Choose the short averaging length after the separated law is fixed.
The same threshold works at every packet length and for all tails. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts DistinctPressure
open DistinctPressure.PacketGain Pressure Pressure.Interval
open scoped Classical
namespace CutOverlaps.History.Profile
open Cells Phase Tail

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m M J k l c e u v N : ℕ} {a b d δ ε t : ℝ}
    {D : Distortion.Data G.map Line.segment}

variable {X Y Z : Type} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure Y} [IsProbabilityMeasure ν]
    {τ : Measure Z} [IsProbabilityMeasure τ]

variable (p : Sep D a) (hol : ∀ i, AnalyticOnNhd ℝ (G.map i) unitInterval)

structure Ready (p : Sep D a) (hol : ∀ i, AnalyticOnNhd ℝ (G.map i) unitInterval)
    (δ : ℝ) (J : ℕ) : Prop where
  nonneg : 0 ≤ δ
  rate : 0 ≤ a
  positive : 1 ≤ J
  wide : ⌈toll D⌉₊ ≤ J
  room : δ*J + 2*(error p hol + three) +
    p.rate hol * ((⌈toll D⌉₊:ℝ)+1) ≤ p.rate hol * J

theorem ready (pos : 0 ≤ δ) (less : δ < a) : ∀ᶠ J in atTop, Ready p hol δ J := by
  have h := sub_pos.mpr (less.trans_le (p.rate_ge hol (pos.trans less.le)))
  obtain ⟨m,wide⟩ := exists_nat_gt ((2*(error p hol + three) +
    p.rate hol * ((⌈toll D⌉₊:ℝ)+1)) / (p.rate hol - δ))
  filter_upwards [eventually_ge_atTop m,eventually_ge_atTop 1,
    eventually_ge_atTop ⌈toll D⌉₊] with J big one toll
  refine ⟨pos,pos.trans less.le,one,toll,?_⟩
  have e := (div_lt_iff₀ h).mp (wide.trans_le (Nat.cast_le.mpr big))
  linarith only [e]

theorem interior (r : Ready p hol δ J) (ν : Measure Y) [IsProbabilityMeasure ν]
    (z : Y → unitInterval) (P : Piece G) (le : u + J ≤ k*n) :
    gap (observed ((p.restart n k).ν.prod ν)
      (watch P (p.restart n k).piece z)) J δ (⌈P.cost⌉₊+u) = 0 := by
  let f := run (p.restart n k).piece z
  have one := r.positive
  have h := r.wide
  have lo : ⌈toll D⌉₊ ≤ u+J := by omega
  have top : ((⌈P.cost⌉₊+u:ℕ):ℝ) ≤ P.cost + ((u+1:ℕ):ℝ) := by
    push_cast
    linarith only [Nat.ceil_lt_add_one (cost_nn P)]
  have bottom : Tail.charge D P + ((u+J-⌈toll D⌉₊:ℕ):ℝ) ≤ ((⌈P.cost⌉₊+u+J:ℕ):ℝ) := by
    rw [Nat.cast_sub lo,Tail.charge]
    push_cast
    linarith only [Nat.le_ceil P.cost,Nat.le_ceil (toll D)]
  have high := scale_upper (μ := (p.restart n k).ν.prod ν) P f top
  have low := scale_lower (μ := (p.restart n k).ν.prod ν) D P f bottom
  have hi := (abs_le.mp (approximation p hol r.rate ν z
    (show u+1 ≤ k*n by omega))).2
  have lp := (abs_le.mp (approximation p hol r.rate ν z
    (show u+J-⌈toll D⌉₊ ≤ k*n by omega))).1
  rw [Nat.cast_sub lo] at lp
  push_cast at lp hi
  apply max_eq_left
  unfold watch
  unfold f at high low
  linarith only [r.room,lp,hi,high,low]

end CutOverlaps.History.Profile
