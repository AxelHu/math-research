import SparseMarkers
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The cubic scale at the fixed parameter 1/1024

We re-use the full address classification of SparseMarkers. The old
notion of Near tells us which inputs feed the primary exit. Iterating
the cubic bound on precisely these inputs gives the smaller width below.
-/

noncomputable section

namespace IsolatedClusters.Plane

open SparseMarkers

/-- The normalised width, before passing to an open Euclidean ball. -/
def width (j : ℕ) : ℝ := (1 / 4 : ℝ) ^ (3 ^ j + 1 : ℕ)

theorem width_pos (j : ℕ) : 0 < width j := by unfold width; positivity

private theorem cube_le_width (j : ℕ) : width j ^ 3 ≤ width j := by
  have hw : width j ≤ 1 :=
    pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)
  exact pow_le_of_le_one (width_pos j).le hw (by decide : (3 : ℕ) ≠ 0)

theorem width_step (j : ℕ) : width (j + 1) = 16 * width j ^ 3 := by
  unfold width
  rw [pow_succ (3 : ℕ) j, pow_succ (1 / 4 : ℝ), pow_succ (1 / 4 : ℝ),
    pow_mul]
  ring

theorem index_lower (j : ℕ) : 3 ^ j ≤ k j := by
  induction j with
  | zero => norm_num [k0]
  | succ j ih => rw [ks, pow_succ]; omega

theorem error_budget (j : ℕ) : r ^ (k j + 1) ≤ width j ^ 3 := by
  have hr : r = (1 / 4 : ℝ) ^ 5 := by norm_num [r]
  rw [width, hr, ← pow_mul, ← pow_mul]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num)
    (by have := index_lower j; omega)

/-- A low primary output must have come from a low input. -/
theorem low_predecessor {j : ℕ} {z : E} (hz : z ∈ K) (hn : Near (j + 1) z) :
    ∃ y ∈ K, Localized j y ∧ z = U (k (j + 1)) y := by
  obtain ⟨y, hy, rfl⟩ := (localized_of_near (valid _) hz hn).2
  rcases (valid j).cover y hy with h | h
  · exact ⟨y, hy, h, rfl⟩
  have hf := (next_far hy h).1
  unfold Near at hn
  unfold Far at hf
  linarith [au (j + 1)]

theorem cubic_width (j : ℕ) {z : E} (hz : z ∈ K) (hn : Near j z) :
    |q j z| ≤ width j := by
  induction j generalizing z with
  | zero =>
    rw [show width 0 = a 0 by norm_num [width, a]]
    exact hn
  | succ j ih =>
    obtain ⟨y, hy, hloc, rfl⟩ := low_predecessor hz hn
    have hq := ih hy hloc.1
    have hw₃ := cube_le_width j
    have hsmall : r ^ (4 * k (j + 1) + 5) ≤ width j :=
      (pm (by rw [ks]; omega : k j + 1 ≤ 4 * k (j + 1) + 5)).trans
        ((error_budget j).trans hw₃)
    have ht : |T (j + 1) y| ≤ 2 * width j := by
      rw [abs_le]
      constructor <;> linarith [T_next j y, abs_le.mp hq]
    have htail := mul_le_mul_of_nonneg_left (localized_x hloc) rp.le
    rw [← pow_succ'] at htail
    have hc := pow_le_pow_left₀ (abs_nonneg _) ht 3
    refine (q_upper _ _).trans ?_
    rw [width_step]
    linarith [error_budget j, pw (k j + 1)]

/-- The prefixed strip has adequate vertical compression at n = 2k_j. -/
theorem radius_eq (j : ℕ) : R (2 * k j) j = r ^ (8 * k j + 7) := by
  rw [R, γ, w, ← pow_add, ← pow_add]
  congr 1
  omega

theorem vertical_budget (j : ℕ) :
    2 * r ^ (6 * (2 * k j) + 1) ≤ width j * R (2 * k j) j := by
  have h₁ := pm (by have := kmin j; omega :
    (k j + 1) + (8 * k j + 7) + 1 ≤ 6 * (2 * k j) + 1)
  rw [pow_succ r (k j + 1 + (8 * k j + 7)), pow_add r (k j + 1) (8 * k j + 7)] at h₁
  have hw₃ := cube_le_width j
  have h₂ := mul_le_mul_of_nonneg_right ((error_budget j).trans hw₃) (pw (8 * k j + 7)).le
  rw [radius_eq]
  have h₃ := mul_pos (pw (k j + 1)) (pw (8 * k j + 7))
  linarith [mul_le_mul_of_nonneg_left (show 2 * r ≤ 1 by norm_num [r]) h₃.le]

theorem ratio_eq (j : ℕ) : 4 * width j = (1 / 4 : ℝ) ^ (3 ^ j : ℕ) := by
  rw [width, pow_succ]
  ring

theorem index_eq (j : ℕ) : 5 * (8 * k j + 7) + 13 = 448 * 6 ^ j := by
  induction j with
  | zero => norm_num [k0]
  | succ j ih => rw [ks, pow_succ]; omega

/-- The sequence of outer radii from the planar theorem. -/
def radius (j : ℕ) : ℝ := r ^ (8 * k j + 7)

def fraction (j : ℕ) : ℝ := (1 / 4 : ℝ) ^ (3 ^ j : ℕ)

def resolution (j : ℕ) : ℝ := fraction j * radius j

def exponent : ℝ := Real.log 3 / Real.log 6

theorem exponent_bounds : 0 < exponent ∧ exponent < 1 := by
  have h := Real.log_pos (by norm_num : (1 : ℝ) < 6)
  exact ⟨div_pos (Real.log_pos (by norm_num)) h, (div_lt_one h).mpr
    (Real.log_lt_log (by norm_num) (by norm_num))⟩

theorem radius_pos (j : ℕ) : 0 < radius j := pw _

theorem fraction_pos (j : ℕ) : 0 < fraction j := by unfold fraction; positivity

theorem fraction_lt (j : ℕ) : fraction j < 1 :=
  pow_lt_one₀ (by norm_num : (0:ℝ) ≤ 1 / 4) (by norm_num) (by positivity)

theorem radius_small (j : ℕ) : radius j ≤ (1 / 4 : ℝ) ^ j :=
  (pm (by have := kmin j; omega : j ≤ 8 * k j + 7)).trans
    (pow_le_pow_left₀ rp.le (by norm_num [r]) _)

theorem fraction_small (j : ℕ) : fraction j ≤ (1 / 4 : ℝ) ^ j := by
  have h : j < (3 : ℕ) ^ j := Nat.lt_pow_self (by decide)
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) h.le

open Filter Topology in
theorem limits :
    Tendsto radius atTop (𝓝 0) ∧ Tendsto (fun j => resolution j / radius j) atTop (𝓝 0) := by
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1 / 4) (by norm_num)
  refine ⟨squeeze_zero (fun j => (radius_pos j).le) radius_small ht, ?_⟩
  have h : (fun j => resolution j / radius j) = fraction := by
    funext j
    exact mul_div_cancel_right₀ _ (radius_pos j).ne'
  rw [h]
  exact squeeze_zero (fun j => (fraction_pos j).le) fraction_small ht

theorem log_outer (j : ℕ) :
    Real.log (1 / radius j) = (8 * (k j : ℝ) + 7) * Real.log 1024 := by
  rw [radius, r, one_div, Real.log_inv, Real.log_pow, one_div, Real.log_inv]
  push_cast
  ring

theorem log_ratio (j : ℕ) :
    Real.log (radius j / resolution j) = Real.log 4 * (3 : ℝ) ^ j := by
  rw [resolution, Real.log_div (radius_pos j).ne' (mul_pos (fraction_pos j) (radius_pos j)).ne',
    Real.log_mul (fraction_pos j).ne' (radius_pos j).ne', fraction, Real.log_pow, one_div,
    Real.log_inv]
  push_cast
  ring

/-- An exact power after the affine change of variable in the log radius. -/
theorem log_scale (j : ℕ) :
    Real.log (radius j / resolution j) =
      Real.log 4 * ((5 * (Real.log (1 / radius j) / Real.log 1024) + 13) / 448) ^ exponent := by
  have hlog := (Real.log_pos (by norm_num : (1 : ℝ) < 1024)).ne'
  have he : (5 * (8 * (k j : ℝ) + 7) + 13) / 448 = (6 : ℝ) ^ j := by
    apply (div_eq_iff (by norm_num : (448:ℝ) ≠ 0)).mpr
    rw [mul_comm _ (448 : ℝ)]
    exact_mod_cast index_eq j
  have hg : ((6 : ℝ) ^ j) ^ exponent = (3 : ℝ) ^ j := by
    apply Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity))
    rw [Real.log_rpow (by positivity), Real.log_pow, Real.log_pow, exponent, mul_left_comm,
      div_mul_cancel₀ _ (Real.log_pos (by norm_num : (1:ℝ) < 6)).ne']
  rw [log_ratio, log_outer, mul_div_cancel_right₀ _ hlog, he, hg]

open Filter Topology in
/-- The exhibited gaps do not reach any fixed power resolution. This
does not assert positivity of the lower spectrum by itself. -/
theorem misses_fixed_power (θ : ℝ) (hp : 0 < θ) (hu : θ < 1) :
    ∀ᶠ j in atTop, radius j ^ θ⁻¹ < resolution j := by
  have he : 0 < θ⁻¹ - 1 := sub_pos.mpr ((one_lt_inv₀ hp).mpr hu)
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num)
  filter_upwards [ht.eventually (gt_mem_nhds he)] with j hj
  have hj' : (3 : ℝ) ^ j < (θ⁻¹ - 1) * 6 ^ j := by
    rw [show (1 : ℝ) / 2 = 3 / 6 by norm_num, div_pow] at hj
    exact (div_lt_iff₀ (by positivity : (0:ℝ) < 6 ^ j)).mp hj
  have h₆ : (6 : ℝ) ^ j ≤ 8 * (k j : ℝ) + 7 := by
    exact_mod_cast (show 6 ^ j ≤ 8 * k j + 7 by have := index_eq j; omega)
  have hh : Real.log (radius j / resolution j) <
      (θ⁻¹ - 1) * Real.log (1 / radius j) := by
    rw [log_ratio, log_outer]
    calc
      _ ≤ Real.log 1024 * (3 : ℝ) ^ j :=
        mul_le_mul_of_nonneg_right (Real.log_le_log (by norm_num) (by norm_num)) (by positivity)
      _ < Real.log 1024 * ((θ⁻¹ - 1) * (8 * (k j : ℝ) + 7)) :=
        mul_lt_mul_of_pos_left (hj'.trans_le (mul_le_mul_of_nonneg_left h₆ he.le))
          (Real.log_pos (by norm_num))
      _ = _ := by ring
  have hρ : 0 < resolution j := mul_pos (fraction_pos _) (radius_pos _)
  apply (Real.log_lt_log_iff (Real.rpow_pos_of_pos (radius_pos j) _) hρ).mp
  rw [Real.log_rpow (radius_pos j)]
  rw [Real.log_div (radius_pos j).ne' hρ.ne', one_div, Real.log_inv] at hh
  linarith

end IsolatedClusters.Plane
