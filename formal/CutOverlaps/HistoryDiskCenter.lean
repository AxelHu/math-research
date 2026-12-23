import CutOverlaps.HistoryDiskTransport

/-! Recentering a transition at zero. Use divided differences,
so the proof works without a complex mean value identity. -/

noncomputable section
open Set Filter Topology Metric
open scoped Classical
namespace CutOverlaps.History.Disks
open Distortion Phase
variable {f g : ℂ → ℂ} {a b c z u : ℂ} {R r M m L t ε : ℝ} {k n : ℕ}

variable {x y γ : ℂ} {C δ B H : ℝ}

theorem reverse_slope (f : ℂ → ℂ) (x y : ℂ) : dslope f x y = dslope f y x := by
  by_cases h : x = y
  · rw [h]
  apply mul_left_cancel₀ (sub_ne_zero.mpr h)
  change (x-y) • dslope f x y = (x-y) • dslope f y x
  rw [sub_smul_dslope,←neg_sub y x,neg_smul,sub_smul_dslope,neg_sub]

theorem Bound.movement (h : Bound f x r C) (hy : y ∈ ball x r) :
    ‖dslope f x y - deriv f x‖ ≤ dist y x * ((2/r)^2*C) := by
  rw [←dslope_same,←sub_smul_dslope,smul_eq_mul,norm_mul,←dist_eq_norm]
  exact mul_le_mul_of_nonneg_left ((h.drop_bound 2).bound y hy) dist_nonneg

def changeRate (r C : ℝ) := (2/(r/2))^2*C

theorem Bound.shift (h : Bound f 0 r C) (small : ‖x‖ < r/2) :
    ‖dslope f 0 x-deriv f x‖ ≤ ‖x‖*changeRate r C ∧
    ‖dslope f 0 x-deriv f 0‖ ≤ ‖x‖*changeRate r C := by
  have localize (z : ℂ) (hz : ‖z‖ ≤ r/2) : Bound f z (r/2) C := by
    have sub : ball z (r/2) ⊆ ball (0:ℂ) r :=
      ball_subset_ball' (by rw [dist_zero_right];linarith)
    exact ⟨half_pos h.positive,h.smooth.mono sub,fun _ hw => h.bound _ (sub hw)⟩
  constructor
  · rw [reverse_slope]
    simpa only [dist_zero_left] using (localize x small.le).movement
      (mem_ball.mpr (by rw [dist_zero_left];exact small : dist (0:ℂ) x < r/2))
  · simpa only [dist_zero_right] using
      (localize 0 (by rw [norm_zero];exact (half_pos h.positive).le)).movement
        (mem_ball.mpr (by rw [dist_zero_right];exact small : dist x (0:ℂ) < r/2))

def baseRate (r C B H : ℝ) :=
  max (H+1+C*(changeRate r C+B)) (2*changeRate r C+B)

theorem Bound.at_base (h : Bound f 0 r C) (pd : 0 < δ) (pg : 0 < ‖γ‖)
    (tiny : ‖γ*x‖ < r/2) (size : ‖γ*x‖ ≤ δ) (cx : ‖x‖ ≤ C) (tag : ‖x-y‖ ≤ δ)
    (first : ‖f (γ*x)-γ*y‖ ≤ H*δ*‖γ‖)
    (second : ‖deriv f (γ*x)-1‖ ≤ B*δ) :
    ‖f 0 / γ‖ ≤ baseRate r C B H * δ ∧
    ‖deriv f 0-1‖ ≤ baseRate r C B H * δ := by
  have pc := h.nn
  have kc : 0 ≤ changeRate r C := mul_nonneg (sq_nonneg _) pc
  obtain ⟨left,right⟩ := h.shift tiny
  have up := mul_le_mul_of_nonneg_right size kc
  let t := dslope f 0 (γ*x)
  have fit : ‖t-1‖ ≤ (changeRate r C+B)*δ := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (deriv f (γ*x)) _).trans ?_
    exact (add_le_add (left.trans up) second).trans_eq (by ring)
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) pd.le)
    rw [norm_div,div_le_iff₀ pg]
    have id : f 0 = (f (γ*x)-γ*y) + γ*(y-x) - γ*x*(t-1) := by
      have j := sub_smul_dslope f 0 (γ*x)
      rw [sub_zero,smul_eq_mul] at j
      unfold t
      linear_combination j
    rw [id]
    refine (norm_sub_le _ _).trans (le_trans (add_le_add (norm_add_le _ _) le_rfl) ?_)
    rw [norm_mul γ (y-x),norm_mul _ (t-1),norm_mul γ x,norm_sub_rev y]
    calc
      _ ≤ H*δ*‖γ‖ + ‖γ‖*δ + ‖γ‖*C*((changeRate r C+B)*δ) := by gcongr
      _ = _ := by ring
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) pd.le)
    refine (norm_sub_le_norm_sub_add_norm_sub _ t _).trans ?_
    rw [norm_sub_rev (deriv f 0)]
    exact (add_le_add (right.trans up) fit).trans_eq (by ring)

end CutOverlaps.History.Disks
