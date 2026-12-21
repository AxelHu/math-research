import TwoLines.CellDistortion
import TwoLines.Scenery

/-!
# A pair of window bounds at the pointwise derivative scales
-/

namespace TwoLines

noncomputable section

open Set MeasureTheory Filter Topology
open scoped ENNReal

theorem maxDist_le_norm (x y : ℂ) : maxDist x y ≤ ‖x-y‖ := by
  rw [norm_sub_rev]
  exact max_le (Complex.abs_re_le_norm _) (Complex.abs_im_le_norm _)

theorem norm_le_window {x y : ℂ} {r : ℝ} (h : y ∈ window x r) :
    ‖x-y‖ ≤ 2*r := by
  rw [norm_sub_rev, two_mul]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans
    (add_le_add (mem_window.mp h).1 (mem_window.mp h).2)

variable (N : ℕ) [NeZero N]

theorem code_same_level {x y : ℝ} (hx : x ∈ Ico (0:ℝ) 1) (hy : y ∈ Ico (0:ℝ) 1)
    (he : digit N x = digit N y) :
    (code N x).im = (code N y).im := by
  rw [code_eq N x, code_eq N y,
    f_im_on (attractor_subset N) (attractor_invEq N) _ (code_mem_attractor N (shift_mem N hx)),
    f_im_on (attractor_subset N) (attractor_invEq N) _ (code_mem_attractor N (shift_mem N hy)), he]

theorem code_cell_distance {n : ℕ} (hn : 0 < n) {x y : ℝ} (hx : x ∈ Ico (0:ℝ) 1)
    (hy : y ∈ addressCell N n x) :
    dist (code N x) (code N y) ≤ 1088 * Real.exp (-costSum N n x) := by
  have hy' := addressCell_subset N n x hy
  have he : digit N x = digit N y := by
    cases n with
    | zero => exact (lt_irrefl _ hn).elim
    | succ n => exact ((mem_addressCell_succ N n hy').mp hy).1
  rw [dist_eq_norm]
  apply (same_level_dist (code_mem N x) (code_mem N y) (code_same_level N hx hy' he)).trans
  change 4 * chartGap N x y ≤ _
  linarith [chartGap_cell N n hy]

theorem code_outside_distance (n : ℕ) {x y : ℝ} (hy : y ∈ Ico (0:ℝ) 1)
    (hn : y ∉ addressCell N n x) :
    eps N / 4 * Real.exp (-costSum N n x) ≤ dist (code N x) (code N y) := by
  rw [dist_eq_norm]
  have h := chartGap_outside N n hy hn
  have h' : chartGap N x y ≤ 16 * ‖code N x - code N y‖ :=
    H_lipschitz (code_mem N x) (code_mem N y)
  linarith

theorem cell_mass_lower {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1) :
    (radix N)⁻¹ ^ n ≤ (law N).real
      (window (code N x) (1088 * Real.exp (-costSum N n x))) := by
  rw [measureReal_def, ← ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _),
    law_apply N (window_closed _ _).measurableSet, ← addressCell_real N n x]
  refine measure_mono fun y hy => ⟨?_, addressCell_subset N n x hy⟩
  have h := code_cell_distance N hn hx hy
  rw [dist_eq_norm] at h
  exact (maxDist_le_norm _ _).trans h

def innerRadius (n : ℕ) (x : ℝ) := eps N / 16 * Real.exp (-costSum N n x)

theorem innerRadius_pos (n : ℕ) (x : ℝ) : 0 < innerRadius N n x :=
  mul_pos (div_pos (eps_pos N) (by norm_num)) (Real.exp_pos _)

theorem cell_mass_upper (n : ℕ) (x : ℝ) :
    (law N).real (window (code N x) (innerRadius N n x)) ≤ (radix N)⁻¹ ^ n := by
  rw [measureReal_def, ← ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _)
    (pow_nonneg (inv_nonneg.mpr (radix_pos N).le) _),
    law_apply N (window_closed _ _).measurableSet, ← addressCell_real N n x]
  apply measure_mono
  rintro y ⟨hw, hy⟩
  by_contra hn
  have h := code_outside_distance N n hy hn
  rw [dist_eq_norm] at h
  have hi := norm_le_window (show code N y ∈ window (code N x) (innerRadius N n x) from hw)
  unfold innerRadius at hi
  linarith [mul_pos (eps_pos N) (Real.exp_pos (-costSum N n x))]

end
end TwoLines
