import TwoLines.Attractor
import TwoLines.Scale

/-!
# Pulling the chart diameter back to a horizontal cylinder

On a fixed horizontal segment it suffices to invert the modulus of
the exponential. This avoids a compactness-dependent inverse constant.
-/

namespace TwoLines

noncomputable section

open Set
open scoped ENNReal

private theorem re_sub_le {x y : ℂ} (hy : y ∈ box) :
    x.re - y.re ≤ 4 * ‖H x - H y‖ := by
  have he := Real.add_one_le_exp (2*x.re - 2*y.re)
  rw [Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg, ← mul_neg, ← Complex.neg_re, ← H_norm x, ← H_norm (-y)] at he
  have hneg : -y ∈ box := by
    simpa [box] using hy
  have hmul : ‖H y‖ * ‖H (-y)‖ = 1 := by
    rw [H_norm, H_norm, ← Real.exp_add, Complex.neg_re, mul_neg,
        add_neg_cancel, Real.exp_zero]
  have h := mul_le_mul_of_nonneg_right (norm_sub_norm_le (H x) (H y)) (norm_nonneg (H (-y)))
  rw [sub_mul, hmul] at h
  have hl := mul_le_mul_of_nonneg_left (H_norm_box hneg).le (norm_nonneg (H x - H y))
  linarith

theorem same_level_dist {x y : ℂ} (hx : x ∈ box) (hy : y ∈ box) (he : x.im = y.im) :
    ‖x - y‖ ≤ 4 * ‖H x - H y‖ := by
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [Complex.sub_im, he, sub_self, abs_zero, add_zero, Complex.sub_re, abs_le]
  have h := re_sub_le (x := y) hx
  rw [norm_sub_rev (H y) (H x)] at h
  exact ⟨by linarith, re_sub_le hy⟩

variable (N : ℕ) [NeZero N]

def cylinder : (n : ℕ) → (Fin n → Letter N) → Set ℂ
  | 0, _ => attractor N
  | n+1, v => f (v 0) '' cylinder n (Fin.tail v)

theorem cylinder_subset (n : ℕ) (v : Fin n → Letter N) :
    cylinder N n v ⊆ attractor N := by
  induction n with
  | zero => exact Set.Subset.rfl
  | succ n ih =>
    rintro _ ⟨x, hx, rfl⟩
    exact (attractor_invEq N).mapsTo _ (ih (Fin.tail v) hx)

theorem cylinder_cover (n : ℕ) : attractor N ⊆ ⋃ v, cylinder N n v := by
  intro z hz
  induction n generalizing z with
  | zero => exact mem_iUnion.mpr ⟨Fin.elim0, hz⟩
  | succ n ih =>
    obtain ⟨i, y, hy, rfl⟩ := (attractor_invEq N).preimage hz
    obtain ⟨v, hv⟩ := mem_iUnion.mp (ih hy)
    refine mem_iUnion.mpr ⟨Fin.cons i v, ?_⟩
    rw [cylinder, Fin.cons_zero, Fin.tail_cons]
    exact mem_image_of_mem _ hv

theorem cylinder_chart_bound (n : ℕ) (v : Fin n → Letter N) {x y : ℂ}
    (hx : x ∈ cylinder N n v) (hy : y ∈ cylinder N n v) :
    ‖H x - H y‖ ≤ 16 * (4 * eps N)^n := by
  induction n generalizing x y with
  | zero =>
    rw [pow_zero, mul_one]
    exact (norm_sub_le _ _).trans (by
      linarith [H_norm_box (attractor_subset N hx), H_norm_box (attractor_subset N hy)])
  | succ n ih =>
    obtain ⟨x, hx, rfl⟩ := hx
    obtain ⟨y, hy, rfl⟩ := hy
    have hx' := attractor_subset N (cylinder_subset N n (Fin.tail v) hx)
    have hy' := attractor_subset N (cylinder_subset N n (Fin.tail v) hy)
    rw [H_f _ hx', H_f _ hy']
    calc
      _ ≤ 4 * eps N * ‖H x - H y‖ :=
        T_norm_sub_le _ (H_norm_box hx').le (H_norm_box hy').le
      _ ≤ 4 * eps N * (16 * (4 * eps N)^n) :=
        mul_le_mul_of_nonneg_left (ih _ hx hy) (mul_nonneg (by norm_num) (eps_pos N).le)
      _ = _ := by ring

theorem cylinder_bound (n : ℕ) (v : Fin n → Letter N) {x y : ℂ}
    (hx : x ∈ cylinder N n v) (hy : y ∈ cylinder N n v) :
    ‖x - y‖ ≤ 64 * (4 * eps N)^n := by
  have hx' := attractor_subset N (cylinder_subset N n v hx)
  have hy' := attractor_subset N (cylinder_subset N n v hy)
  have hc := cylinder_chart_bound N n v hx hy
  cases n with
  | zero =>
    rw [pow_zero, mul_one]
    apply (norm_sub_le _ _).trans
    linarith [Complex.norm_le_abs_re_add_abs_im x, Complex.norm_le_abs_re_add_abs_im y,
      hx'.1, hx'.2, hy'.1, hy'.2]
  | succ n =>
    have he : x.im = y.im := by
      obtain ⟨x, hx, rfl⟩ := hx
      obtain ⟨y, hy, rfl⟩ := hy
      rw [f_im_on (attractor_subset N) (attractor_invEq N) _
            (cylinder_subset N n (Fin.tail v) hx),
          f_im_on (attractor_subset N) (attractor_invEq N) _
            (cylinder_subset N n (Fin.tail v) hy)]
    linarith [same_level_dist hx' hy' he]

theorem cylinder_ediam (n : ℕ) (v : Fin n → Letter N) :
    Metric.ediam (cylinder N n v) ≤ ENNReal.ofReal (64 * (4 * eps N)^n) := by
  refine Metric.ediam_le fun x hx y hy => ?_
  rw [edist_dist, dist_eq_norm]
  exact ENNReal.ofReal_le_ofReal (cylinder_bound N n v hx hy)

end
end TwoLines
