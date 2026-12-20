import TwoLines.Lift
import TwoLines.Difference

/-!
# The complex derivative, univalence and a strict contraction bound
-/

namespace TwoLines

noncomputable section

open scoped NNReal

variable {N : ℕ} [NeZero N]

theorem f_injOn (i : Letter N) : Set.InjOn (f i) box := by
  intro x hx y hy h
  apply H_injOn hx hy
  apply T_inj i (H_norm_box hx).le (H_norm_box hy).le
  rw [← H_f i hx, h, H_f i hy]

theorem f_hasDerivAt (i : Letter N) {z : ℂ} (hz : z ∈ box) :
    HasDerivAt (f i) (df i z) z := by
  have hs : (sign i : ℂ) ≠ 0 := by
    rw [← norm_pos_iff, norm_sign]
    norm_num
  have ht := (T_hasDerivAt i (H_norm_box hz).le).comp z (H_hasDerivAt z)
  have hv : HasDerivAt (value i) ((sign i : ℂ) * (dT i (H z) * (2 * H z))) z :=
    ht.const_mul _
  have hl := (hv.clog (value_mem_slitPlane i hz)).div_const (2 : ℂ)
  refine (hl.const_add ((height i : ℂ) * Complex.I)).congr_deriv ?_
  unfold value df
  field_simp

theorem df_ne_zero (i : Letter N) {z : ℂ} (hz : z ∈ box) : df i z ≠ 0 :=
  div_ne_zero (mul_ne_zero (H_ne_zero z) (dT_ne_zero i (H_norm_box hz).le))
    (T_ne_zero i (H_norm_box hz).le)

theorem df_norm_le (i : Letter N) {z : ℂ} (hz : z ∈ box) :
    ‖df i z‖ ≤ 32 * eps N / (1 - 16 * eps N) := by
  rw [df, norm_div, norm_mul]
  have h := (H_norm_box hz).le
  apply div_le_div₀ (mul_nonneg (by norm_num) (eps_pos N).le) _
    (by linarith [eps_le N]) (T_norm_lower i h)
  calc
    _ ≤ 8 * (4 * eps N) := mul_le_mul h (dT_norm_le i h) (norm_nonneg _) (by norm_num)
    _ = _ := by ring

theorem contraction_bound (N : ℕ) [NeZero N] :
    32 * eps N / (1 - 16 * eps N) < 1/20 := by
  rw [div_lt_iff₀ (by linarith [eps_le N] : 0 < 1 - 16 * eps N)]
  linarith [eps_le N]

theorem f_lipschitz (i : Letter N) {x y : ℂ} (hx : x ∈ box) (hy : y ∈ box) :
    ‖f i x - f i y‖ ≤ 32 * eps N / (1 - 16 * eps N) * ‖x - y‖ := by
  refine convex_box.norm_image_sub_le_of_norm_deriv_le
    (fun z hz => (f_hasDerivAt i hz).differentiableAt) ?_ hy hx
  intro z hz
  rw [(f_hasDerivAt i hz).deriv]
  exact df_norm_le i hz

theorem f_contract (i : Letter N) {x y : ℂ} (hx : x ∈ box) (hy : y ∈ box) :
    ‖f i x - f i y‖ ≤ 1/20 * ‖x - y‖ :=
  (f_lipschitz i hx hy).trans (mul_le_mul_of_nonneg_right
    (contraction_bound N).le (norm_nonneg _))

theorem f_lipschitzOnWith (i : Letter N) :
    LipschitzOnWith (1/20 : ℝ≥0) (f i) box := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  rw [dist_eq_norm, dist_eq_norm]
  simpa using f_contract i hx hy

end
end TwoLines
