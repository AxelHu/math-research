import CutOverlaps.GridInformation

/-! A finite instance of the grid calculation. The coarse grid
and the recovered input grids may have arbitrarily many cells.
The two conditional entropy errors are summed once. For finite
approximations to the past we allow a one-letter slack 1/(N+1). -/

noncomputable section
open Set MeasureTheory
namespace CutOverlaps.Grid

variable {Ω : Type*} [MeasurableSpace Ω]

structure Observations (Ω : Type*) [MeasurableSpace Ω] where
  H : Cells Ω
  J : Cells Ω
  S : Cells Ω
  Y : Cells Ω
  past : Cells Ω
  coarse : Cells Ω
  fine : Cells Ω
  includes : J.refines H
  nested : fine.refines coarse

structure Trace (μ : Measure Ω) (W : Cells Ω) (v : Observations Ω) (K d : ℝ) (N : ℕ) where
  m : ℕ
  history : ℕ → Cells Ω
  letter : ℕ → Cells Ω
  lo : ℕ → Cells Ω
  hi : ℕ → Cells Ω
  start : history 0 = v.past.pair v.S
  advance : ∀ i < m, history (i+1) = (history i).pair (letter i)
  reads : (history m).refines (W.pair v.J)
  size : (m:ℝ) ≤ K*N
  profile : ∀ i < m, Cells.entropy μ univ (letter i) ((history i).pair (lo i)) -
    Cells.entropy μ univ (letter i) ((history i).pair (hi i)) ≤ d + 1/((N:ℝ)+1)
  errors : (∑ i ∈ Finset.range m,
    (Cells.entropy μ univ (lo i) ((history i).pair v.coarse) +
      Cells.entropy μ univ v.fine ((history i).pair (hi i)))) ≤ K

variable {μ : Measure Ω} [IsFiniteMeasure μ] {W : Cells Ω} {v : Observations Ω}
    {K d : ℝ} {N : ℕ}

theorem Trace.price (t : Trace μ W v K d N) (hk : 0 ≤ K) (hd : 0 ≤ d) :
    Cells.cmi μ (W.pair v.J) v.fine ((v.past.pair v.S).pair v.coarse) ≤
      K*((N:ℝ)*d) + K + K := by
  have b := Cells.letters μ t.advance t.reads v.nested t.lo t.hi t.profile t.errors
  rw [t.start,mul_add] at b
  refine b.trans (add_le_add (add_le_add ?_ ?_) le_rfl)
  · rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right t.size hd
  · rw [←mul_div_assoc,mul_one]
    exact (div_le_iff₀ (by positivity : 0 < (N:ℝ)+1)).mpr
      (t.size.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hk))

end CutOverlaps.Grid
