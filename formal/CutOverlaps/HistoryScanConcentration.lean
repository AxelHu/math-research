import CutOverlaps.HistoryScanBand

/-! A high-measure band for the row contraction, obtained
from the independent letters of the record process. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sets.Scan
open Cells Dictionary Angles TestGeometry DistinctPressure.PacketGain Phase Components
variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}
    {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    {X Y Z : Type}

variable {q : Pack A} {d h M : ℝ}

variable (cost : Costs q φ I d h M)
include cost

theorem Costs.band {l a b : ℕ} {s β : ℝ} (pos : 0 < s) (rare : l*M^2 ≤ β*s^2)
    (lo : a + s + l * (d + 1) ≤ (l:ℝ) * width q φ)
    (hi : (l:ℝ) * width q φ + s + l * (d + 1) ≤ b) :
    ∃ T, Band q φ I l a b T ∧ q.paths.real Tᶜ ≤ β := by
  let c := Clock.mean (records q) (charge q φ)
  let data (x : Path q.R) := Clock.total (records q) (charge q φ) l x
  let T := {x | |data x - l*c| < s}
  have low : (width q φ:ℝ) ≤ c := sub_nonneg.mp cost.width_gap.1
  have high : c ≤ width q φ + (1:ℝ) := by unfold c; linarith only [cost.width_gap.2]
  have bounds (x : Path q.R) (hx : x ∈ T) :
      (a:ℝ) ≤ data x - l*d ∧ data x + l*d ≤ b := by
    obtain ⟨left,right⟩ := abs_lt.mp (show |data x - l*c| < s from hx)
    have nn : 0 ≤ (l:ℝ) := by positivity
    constructor
    · linarith only [nn,left,lo,mul_le_mul_of_nonneg_left low nn]
    linarith only [right,hi,mul_le_mul_of_nonneg_left high nn]
  refine ⟨T,⟨?_,?_,?_⟩,?_⟩
  · simpa only [T,data,Real.norm_eq_abs] using
      (measurableSet_lt ((Clock.total_meas (records q) (charge q φ) l).sub_const ((l:ℝ)*c)).norm
        (measurable_const (a := s)))
  · intro x hx y hy z hz
    exact (cost.product l x hy hz).2.trans (mul_le_mul_of_nonneg_right
      (tolerance_anti (bounds x hx).1) dist_nonneg)
  · intro x hx y hy z hz
    have bound := (mul_le_mul_of_nonneg_right (tolerance_anti (bounds x hx).2) dist_nonneg).trans
      (cost.product l x hy hz).1
    rw [tolerance_nat,one_div,inv_pow,inv_mul_le_iff₀ (by positivity)] at bound
    exact bound
  have same : Tᶜ = {x | s ≤ |data x - l*c|} := by ext; simp [T]
  rw [same]
  exact Clock.concentration (q := records q) cost.range pos rare


end CutOverlaps.History.Sets.Scan
