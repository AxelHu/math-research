import CutOverlaps.PairGeometry
import CutOverlaps.LinePeriodic
import Mathlib.Analysis.Calculus.DSlope

/-! Moving tails and the first order displacement of the actual
periodic points. The ratio is signed even for reversing letters. -/

noncomputable section
open Set Filter Topology Function Metric
namespace CutOverlaps.Line.Period
open Swap

def Points (g P : ℝ → ℝ) (x : ℕ → ℝ) : Prop :=
  ∀ n, x n ∈ segment ∧ (g^[n] ∘ P) (x n) = x n

def value (g P : ℝ → ℝ) (c : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  |deriv (g^[n] ∘ P) x| / |deriv g c| ^ n

def series (g P : ℝ → ℝ) (c : ℝ) (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  value g P c n (x n)

variable {g P : ℝ → ℝ} {c : ℝ} {x : ℕ → ℝ}

theorem points (forward : MapsTo g segment segment) (smooth : Regular g)
    (inv : MapsTo P segment segment) (an : Regular P) :
    ∃ x, Points g P x := by
  have all (n : ℕ) : ∃ z ∈ segment, (g^[n] ∘ P) z = z := by
    have cont := (smooth.smooth.continuousOn.iterate forward n).comp an.smooth.continuousOn inv
    obtain ⟨z,hz,e⟩ := exists_mem_Icc_isFixedPt_of_mapsTo cont zero_le_one
      ((forward.iterate n).comp inv)
    exact ⟨z,hz,e.eq⟩
  exact Classical.axiomOfChoice all

variable (q : Linearizer g c) (hc : c ∈ segment) (forward : MapsTo g segment segment)
    (slope : 0 < |deriv g c| ∧ |deriv g c| < 1)
    (inv : MapsTo P segment segment) (moved : P c ≠ c)
    (pts : Points g P x)

include q hc forward slope inv moved pts

theorem converge : Tendsto x atTop (𝓝 c) := by
  refine Metric.tendsto_nhds.mpr fun ε pos => ?_
  filter_upwards [q.near_center forward hc slope.2 (abs_pos.mp slope.1) inv moved ε pos]
    with n close
  exact (close (x n) (pts n).1 (pts n).2).2

theorem displacement (an : Regular P) :
    ∃ b : ℝ, b ≠ 0 ∧
      Tendsto (fun n => (x n-c) / deriv g c ^ n) atTop (𝓝 b) := by
  have near := converge q hc forward slope inv moved pts
  have pos : q.h (P c) ≠ 0 := by
    intro eq
    have bad := q.lower (inv hc) hc
    rw [eq,q.center,dist_self,mul_zero] at bad
    exact moved (dist_le_zero.mp bad)
  have den : dslope q.h c c ≠ 0 := by rw [dslope_same]; exact q.regular _ hc
  have dc := continuousAt_dslope_same.mpr (q.analytic _ hc).differentiableAt
  have num := ((q.analytic _ (inv hc)).continuousAt.comp (an.smooth _ hc).continuousAt).tendsto
  have top := num.comp near
  have bot := dc.tendsto.comp near
  refine ⟨_,div_ne_zero pos den,(top.div bot den).congr' ?_⟩
  filter_upwards [bot.eventually_ne den] with n nz
  change q.h (P (x n)) / dslope q.h c (x n) = _
  have cross := sub_smul_dslope q.h c (x n)
  rw [smul_eq_mul,q.center,sub_zero] at cross
  have key := q.iterated forward n (inv (pts n).1)
  have fixed := (pts n).2
  rw [comp_apply] at fixed
  rw [fixed] at key
  rw [key] at cross
  change dslope q.h c (x n) ≠ 0 at nz
  rw [div_eq_div_iff nz (pow_ne_zero n (abs_pos.mp slope.1)),mul_comm]
  exact cross.symm

end CutOverlaps.Line.Period
