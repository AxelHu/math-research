import BoundedRemainder.Reverse

/-! The local information function and entropy on an arbitrary event. -/

noncomputable section

namespace BoundedRemainder

open Finset

variable {Ω : Type*} {s t : Finset Ω} {w : Ω → ℝ}

def localInfo (s : Finset Ω) (w : Ω → ℝ) (R : Ω → ℕ) (K : ℝ) (x : Ω) :=
  max 0 (1 + Real.log (mass (cell s R (R x)) w) / K)

def impurity (z : ℝ) := min z (1-z)

def defect (s : Finset Ω) (w : Ω → ℝ) (c : Ω → ℝ) :=
  ∑ x ∈ s, w x * impurity (c x)

theorem local_range (hw : ∀ x ∈ s, 0 < w x) (hn : mass s w = 1)
    (R : Ω → ℕ) {K : ℝ} (hk : 0 < K) {x : Ω} (hx : x ∈ s) :
    0 ≤ localInfo s w R K x ∧ localInfo s w R K x ≤ 1 := by
  have h := Real.log_le_log (cell_pos hw (mem_image_of_mem R hx))
    (mass_mono hw (cell_sub _ _ _))
  rw [hn, Real.log_one] at h
  exact ⟨le_max_left _ _, max_le zero_le_one
    (add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg h hk.le))⟩

theorem low_info_cost (hw : ∀ x ∈ s, 0 < w x) (hn : mass s w = 1)
    {R : Ω → ℕ} {K : ℝ} (hk : 0 < K) (ht : t ⊆ s)
    (hlow : ∀ x ∈ t, localInfo s w R K x ≤ 1/2) :
    mass t w * K - (K * defect s w (localInfo s w R K) + 1) ≤ entropy t w R := by
  let c := localInfo s w R K
  have hdef : 0 ≤ mass t w := mass_nonneg fun x hx => hw x (ht hx)
  have hterm (x : Ω) (hx : x ∈ t) :
      K - impurity (c x) * K + Real.log (mass t w) ≤
      Real.log (mass t w) - Real.log (mass (cell t R (R x)) w) := by
    have hm : mass (cell t R (R x)) w ≤ mass (cell s R (R x)) w := by
      refine mass_mono (fun y hy => hw y (cell_sub _ _ _ hy)) ?_
      intro y hy
      exact mem_filter.mpr ⟨ht (mem_filter.mp hy).1, (mem_filter.mp hy).2⟩
    have hh := Real.log_le_log (cell_pos (fun y hy => hw y (ht hy))
      (mem_image_of_mem R hx)) hm
    have hc : 1 + Real.log (mass (cell s R (R x)) w) / K ≤ c x := le_max_right _ _
    have hcx : c x ≤ 1/2 := hlow x hx
    have hd := (div_le_iff₀ hk).mp
      (show Real.log (mass (cell s R (R x)) w) / K ≤ c x - 1 by linarith)
    rw [impurity, min_eq_left (by linarith : c x ≤ 1-c x)]
    linarith
  have hb : mass t w * K - defect t w c * K + mass t w * Real.log (mass t w) ≤
      entropy t w R := by
    calc
      _ = ∑ x ∈ t, w x * (K - impurity (c x) * K + Real.log (mass t w)) := by
        simp only [mul_add, mul_sub, ← mul_assoc, sum_add_distrib,
          sum_sub_distrib, ← sum_mul, mass, defect]
      _ ≤ _ := sum_le_sum fun x hx => mul_le_mul_of_nonneg_left
        (hterm x hx) (hw x (ht hx)).le
  have hsub : defect t w c ≤ defect s w c := by
    refine sum_le_sum_of_subset_of_nonneg ht fun x hx _ => ?_
    have h := local_range hw hn R hk hx
    exact mul_nonneg (hw x hx).le (le_min h.1 (sub_nonneg.mpr h.2))
  have hlog := EntropyTangents.log_support hdef zero_lt_one
  rw [Real.log_one] at hlog
  change mass t w * K - (K * defect s w c + 1) ≤ _
  linarith [mul_le_mul_of_nonneg_right hsub hk.le]

theorem high_info_cost (hw : ∀ x ∈ s, 0 < w x) (hn : mass s w = 1)
    {R : Ω → ℕ} {K : ℝ} (hk : 0 < K) (ht : t ⊆ s)
    (hhigh : ∀ x ∈ t, 1/2 < localInfo s w R K x) :
    entropy t w R ≤ K * defect s w (localInfo s w R K) := by
  let c := localInfo s w R K
  have hsub : defect t w c ≤ defect s w c := by
    refine sum_le_sum_of_subset_of_nonneg ht fun x hx _ => ?_
    have h := local_range hw hn R hk hx
    exact mul_nonneg (hw x hx).le (le_min h.1 (sub_nonneg.mpr h.2))
  refine (conditional_cost hw ht R).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left hsub hk.le))
  rw [hn, Real.log_one, defect, mul_sum]
  refine sum_le_sum fun x hx => le_of_eq ?_
  have hcx : 1/2 < c x := hhigh x hx
  have hpos : 0 < 1 + Real.log (mass (cell s R (R x)) w) / K := by
    have h := hhigh x hx
    unfold localInfo at h
    exact lt_of_le_of_lt (by norm_num : (0:ℝ) ≤ 1/2)
      ((lt_max_iff.mp h).resolve_left (by norm_num))
  have he : c x = 1 + Real.log (mass (cell s R (R x)) w) / K :=
    max_eq_right hpos.le
  rw [impurity, min_eq_right (by linarith : 1-c x ≤ c x), he]
  field_simp
  ring

theorem SameLaw.local_stat {R R' : Ω → ℕ} (h : SameLaw s w R R')
    (K : ℝ) (g : ℝ → ℝ) :
    (∑ x ∈ s, w x * g (localInfo s w R K x)) =
      ∑ x ∈ s, w x * g (localInfo s w R' K x) := by
  have hcell (a : ℕ) : mass (cell s R a) w = mass (cell s R' a) w := by
    have h₀ := h (fun r => if r = a then 1 else 0)
    simpa only [cell, mass, sum_filter, mul_ite, mul_one, mul_zero] using h₀
  unfold localInfo
  simp_rw [hcell]
  exact h fun r => g (max 0 (1 + Real.log (mass (cell s R' r) w) / K))

end BoundedRemainder
