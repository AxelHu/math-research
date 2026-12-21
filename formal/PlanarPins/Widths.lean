import PlanarPins.TracePowers

/-! Exact annular scales and stopping index for the Gaussian recursion. -/

noncomputable section
open Finset Real MeasureTheory
open scoped Classical

namespace PlanarPins


namespace Trace

def rank (t : ℝ) := ⌊(2*rho t-margin t/4-margin t/8)/(margin t/400)⌋₊
def level (t : ℝ) (j : ℕ) := 2*rho t-margin t/4-j*(margin t/400)
def gap (t : ℝ) := margin t/800
def width (t : ℝ) (j : ℕ) := level t j - gap t
def topScale (t : ℝ) := 2*rho t+xi t
def lastCost (t : ℝ) := 101*margin t/800+growth t

variable {t : ℝ} (l : Line t)
include l

theorem terminal_range :
    margin t/8 ≤ level t (rank t) ∧ level t (rank t) < margin t/8+margin t/400 := by
  have hn : margin t ≤ rho t := min_le_left _ _
  have hm : 0 < margin t/400 := by linarith only [l.m]
  have h : 0 ≤ (2*rho t-margin t/4-margin t/8)/(margin t/400) :=
    div_nonneg (by linarith only [l.m,hn]) hm.le
  have ha := (le_div_iff₀ hm).mp (Nat.floor_le h)
  have hb := (div_lt_iff₀ hm).mp
    (Nat.lt_floor_add_one ((2*rho t-margin t/4-margin t/8)/(margin t/400)))
  unfold rank level
  exact ⟨by linarith only [ha],by linarith only [hb]⟩

theorem early (j : ℕ) : width t j ≤ 2*rho t := by
  unfold width level gap
  linarith only [l.m,mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) l.m.le]

theorem contained (j : ℕ) : level t j-margin t/200 ≤ width t (j+1) := by
  unfold width level gap
  push_cast
  linarith only [l.m]

theorem final_width : width t (rank t) ≤ 101*margin t/800 := by
  unfold width gap
  linarith only [(terminal_range l).2]

theorem cost : topScale t-width t 0+lastCost t ≤ 38*margin t/100 := by
  unfold width level topScale gap lastCost growth
  rw [Nat.cast_zero]
  linarith only [l.x_le,l.m]

theorem entry : width t 0 ≤ topScale t := by
  unfold topScale
  linarith only [early l 0,l.x]

theorem gauss_tax : 0 < gap t := div_pos l.m (by norm_num)

theorem mid_length (j : ℕ) :
    -7*rho t/3 + growth t + width t j ≤ lastCost t := by
  unfold lastCost
  linarith only [early l j,l.b,l.m]

theorem end_length (j : ℕ) :
    growth t-2+width t j ≤ lastCost t := by
  have hu : rho t < 1/2 := by unfold rho;linarith only [l.lower]
  unfold lastCost
  linarith only [early l j,hu,l.m]

end Trace

end PlanarPins
