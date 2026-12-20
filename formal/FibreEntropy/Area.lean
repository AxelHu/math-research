import FibreEntropy.Footprint
import Mathlib.Tactic.Ring

/-!
# The area bound without a logarithmic loss

The length budget is integrated against the drops in real width. In the
induction we subtract the part already covered by the previous depth. This
moves every integer rounding of the width into a single endpoint term.
-/

open Real

namespace FibreEntropy
noncomputable section
open Stage

theorem area_step {U W B K C J t y m l l' : ℝ}
    (hC : 0 ≤ C) (hU : 0 < U) (hy : y ≤ B + K * (l / U)) :
    (C * (U+W) + J) * (y-t) + (C * ((B-y)*W + K*l') + J*(m-y)) ≤
      C * ((B-t)*(U+W) + K*(l+l')) + J*(m-t) := by
  have h : y * U ≤ B * U + K * l := by
    have h₁ := mul_le_mul_of_nonneg_right hy hU.le
    rwa [add_mul, mul_assoc K, div_mul_cancel₀ _ hU.ne'] at h₁
  linear_combination C * h

variable {ι : Type*} [DecidableEq ι] {v : ι → ℕ} {w : ι → ℝ}
  {s : Finset ι} {d : ℕ} {base : ℝ} {l : List (Stage ι)}
  {width length : ℝ → ℕ} {limit : ℕ} {B K C J : ℝ}

/-- A conditional bound for the region of the union beyond depth `t`. -/
theorem Plan.area_from (plan : Plan v w s d base l)
    (hw : ∀ i, 0 < w i) (hwid : Monotone width) (hlen : Monotone length)
    (hwidth : ∀ z : ℝ, 0 ≤ z → (width z : ℝ) ≤ C*z + J)
    (hlength : ∀ z : ℝ, 0 ≤ z → (length z : ℝ) ≤ B + K*z)
    (hC : 0 ≤ C) (hJ : 0 ≤ J)
    (hcap : ∀ u ∈ l, length (u.ratio v w) ≤ limit)
    {t : ℕ} (ht : t ≤ length base) (ht' : t ≤ limit) :
    ((beyond (footprint v w width length l) t).card : ℝ) ≤
      C * ((B-t)*(∑ i ∈ s, w i) + K * log d) + J*(limit-t : ℝ) := by
  induction plan generalizing t with
  | nil =>
    have h : (t : ℝ) ≤ limit := by exact_mod_cast ht'
    simp only [footprint, beyond, Finset.filter_empty, Finset.card_empty, Nat.cast_zero,
      Finset.sum_empty, mul_zero, Nat.cast_one, Real.log_one, add_zero, zero_add]
    exact mul_nonneg hJ (sub_nonneg.mpr h)
  | @cons s d base x tail hd hx _ hb hnext ih =>
    let u : Stage ι := ⟨s, d, x⟩
    let y := length (u.ratio v w)
    have hty : t ≤ y := ht.trans (hlen hb)
    have hym : y ≤ limit := hcap u List.mem_cons_self
    have hrec := ih (fun z hz => hcap z (List.mem_cons_of_mem u hz)) le_rfl hym
    have hW : 0 ≤ u.total w := Finset.sum_nonneg fun i _ => (hw i).le
    have hsub : ∀ p ∈ footprint v w width length tail, p.1 < width (u.total w) := by
      intro p hp
      refine (hnext.first_coord hw hwid p hp).trans_le (hwid ?_)
      change (∑ i ∈ s.erase x, w i) ≤ ∑ i ∈ s, w i
      rw [← s.add_sum_erase w hx]
      exact le_add_of_nonneg_left (hw x).le
    have hcard := beyond_card (width (u.total w)) y t hsub
    rw [footprint]
    refine (Nat.cast_le.mpr hcard).trans ?_
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hty]
    have hty' : (t : ℝ) ≤ y := by exact_mod_cast hty
    refine (add_le_add (mul_le_mul_of_nonneg_right (hwidth _ hW) (sub_nonneg.mpr hty'))
      hrec).trans ?_
    have he : log d = log (u.lost v) + log (u.nextDen v) := by
      have hD : 0 < u.lost v := residual_pos hd _
      have hg : 0 < u.nextDen v := Nat.gcd_pos_of_pos_left _ hd
      have hprod : u.lost v * u.nextDen v = d := recombine _ _
      rw [← Real.log_mul (Nat.cast_pos.mpr hD).ne' (Nat.cast_pos.mpr hg).ne',
        ← Nat.cast_mul, hprod]
    have htotal : u.total w = w x + ∑ i ∈ s.erase x, w i :=
      (s.add_sum_erase w hx).symm
    rw [htotal, he, ← s.add_sum_erase w hx]
    exact area_step hC (hw x) (hlength _ (ratio_nonneg v hd (hw x)))

/-- Area from the origin. The constant term from the width appears only
once, multiplied by the maximum allowed length. -/
theorem Plan.area (plan : Plan v w s d 0 l)
    (hw : ∀ i, 0 < w i) (hwid : Monotone width) (hlen : Monotone length)
    (hwidth : ∀ z : ℝ, 0 ≤ z → (width z : ℝ) ≤ C*z + J)
    (hlength : ∀ z : ℝ, 0 ≤ z → (length z : ℝ) ≤ B + K*z)
    (hC : 0 ≤ C) (hJ : 0 ≤ J)
    (hcap : ∀ u ∈ l, length (u.ratio v w) ≤ limit) :
    ((footprint v w width length l).card : ℝ) ≤
      C * (B*(∑ i ∈ s, w i) + K * log d) + J*limit := by
  simpa [beyond] using plan.area_from hw hwid hlen hwidth hlength hC hJ hcap
    (Nat.zero_le _) (Nat.zero_le _)

end
end FibreEntropy
