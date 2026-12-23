import CutOverlaps.HistoryTailIncrement

/-! Extend the one-packet upper estimate to an arbitrary window.
Round the length up to whole packets, then use the localized lower
bound on the discarded final segment only. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts DistinctPressure
open DistinctPressure.PacketGain Pressure Pressure.Interval
open scoped Classical
namespace CutOverlaps.History.Tail
open Cells Components Phase

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k l : ℕ} {a b c d e t : ℝ}
    {D : Distortion.Data G.map Line.segment}

variable {μ : Measure unitInterval} [IsProbabilityMeasure μ]
    {u N v : ℕ} {δ : ℝ}

def Upper (μ : Measure unitInterval) (d δ c : ℝ) :=
  ∀ u N : ℕ, level μ (u+N) ≤ level μ u + (d+δ)*N + c

def WindowFloor (μ : Measure unitInterval) (d δ c : ℝ) :=
  ∀ u N : ℕ, Lower μ (bins (u+N)) (bins u) (d*N) (δ*N+c)

theorem diff (μ : Measure unitInterval) [IsProbabilityMeasure μ] (u N : ℕ) :
    level μ (u+N) = level μ u + entropy μ univ (bins (u+N)) (bins u) :=
  difference (bins_nested (Nat.le_add_right _ _))

omit [IsProbabilityMeasure μ] in
theorem many_steps (step : ∀ u : ℕ, level μ (u+v) ≤ level μ u + d*v)
    (u j : ℕ) : level μ (u+j*v) ≤ level μ u + d*(j*v) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.succ_mul,← Nat.add_assoc,Nat.cast_succ]
    linarith only [ih,step (u+j*v)]

theorem WindowFloor.upper (h : WindowFloor μ d δ c) (nn : 0 ≤ δ) (pos : 0 < v)
    (step : ∀ u : ℕ, level μ (u+v) ≤ level μ u + (d+δ)*v) :
    Upper μ d δ (2*δ*v+c) := by
  intro u N
  let j := N/v+1
  have below : N ≤ j*v := by
    have e := Nat.mod_add_div N v
    have lt := Nat.mod_lt N pos
    rw [mul_comm v] at e
    rw [show j = N/v+1 from rfl,Nat.add_mul,Nat.one_mul]
    omega
  let m := j*v-N
  have small : m ≤ v := by
    have le := Nat.div_mul_le_self N v
    unfold m j
    rw [Nat.add_mul,Nat.one_mul]
    omega
  have cap : (m:ℝ) ≤ v := by exact_mod_cast small
  have nm : N+m = j*v := Nat.add_sub_of_le below
  have fee := (h (u+N) m).total
  have high := many_steps step u j
  have eq : (N:ℝ)+m = j*v := by exact_mod_cast nm
  rw [←nm,←Nat.add_assoc,diff μ (u+N) m,←eq] at high
  linarith only [high,fee,mul_le_mul_of_nonneg_left cap nn]

theorem WindowFloor.lists (h : WindowFloor μ d δ c) (top : Upper μ d δ e)
    (positive : 0 < N) {θ β : ℝ} (wide : d < θ)
    (room : 2*δ*N+c+e ≤ β/2*((θ-d)*N)) :
    Nonempty (Probe.ShortTails μ (fun x => x.val) N ⌊(2:ℝ)^(θ*N)⌋₊ β) := by
  refine short (a := d*N) (b := δ*N+c) (c := (d+δ)*N+e) (fun u => h u N) ?_
    (mul_lt_mul_of_pos_right wide (by exact_mod_cast positive)) ?_
  · intro u
    linarith only [top u N,diff μ u N]
  linarith only [room]

omit [IsProbabilityMeasure μ] in
theorem WindowFloor.weaken (h : WindowFloor μ d δ c) (large : c ≤ e) : WindowFloor μ d δ e :=
  fun u N => (h u N).mono le_rfl (add_le_add le_rfl large)

omit [IsProbabilityMeasure μ] in
theorem Upper.weaken (h : Upper μ d δ c) (large : c ≤ e) : Upper μ d δ e :=
  fun u N => (h u N).trans (add_le_add le_rfl large)

end CutOverlaps.History.Tail
