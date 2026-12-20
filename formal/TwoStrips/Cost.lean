import TwoStrips.ShortRelation

/-!
# Explicit degree-height cost from the coefficient box
-/

open Polynomial Real
open scoped Polynomial

namespace TwoStrips
noncomputable section

variable {r M a b : ℕ} {U : ℤ} {p : ℤ[X]} {s t A : ℝ}

theorem box_geometry (hA : 1 ≤ A) (ht : A ≤ t)
    (hs : s = √(t*A)) (hr : r = ⌈s/A⌉₊) :
    A ≤ s ∧ 0 < r ∧ t ≤ (r : ℝ)*s ∧ (r : ℝ)*A ≤ 2*s := by
  have ha : 0 < A := by linarith
  have ht₀ : 0 < t := by linarith
  have has : A ≤ s := by
    rw [hs, Real.le_sqrt ha.le (by positivity)]
    nlinarith
  have hs₀ : 0 < s := by linarith
  have he : s^2 = t*A := by rw [hs, Real.sq_sqrt (by positivity)]
  have hr₁ : s ≤ (r : ℝ)*A := by
    rw [hr]
    exact (div_le_iff₀ ha).mp (Nat.le_ceil _)
  have hr₂ : (r : ℝ) < s/A+1 := by rw [hr]; exact Nat.ceil_lt_add_one (by positivity)
  refine ⟨has, by rw [hr]; exact Nat.ceil_pos.mpr (by positivity), ?_, ?_⟩
  · apply le_of_mul_le_mul_right _ ha
    nlinarith [mul_le_mul_of_nonneg_right hr₁ hs₀.le]
  · have h := (lt_div_iff₀ ha).mp (by linarith : (r : ℝ)-1 < s/A)
    linarith

theorem box_cardinality (hb : 0 < b) (ht : log (2*(b : ℝ)) ≤ (r : ℝ)*s)
    (hM : M = ⌈exp s⌉₊) : b < (M+1)^r := by
  have h₁ : exp s ≤ (M : ℝ)+1 := by
    rw [hM]
    exact (Nat.le_ceil _).trans (by linarith)
  have h₂ := pow_le_pow_left₀ (Real.exp_pos _).le h₁ r
  rw [← Real.exp_nat_mul] at h₂
  have h₃ := (Real.log_le_iff_le_exp (by positivity : 0 < 2*(b : ℝ))).mp ht
  have hb' : 0 < (b : ℝ) := by positivity
  exact_mod_cast (show (b : ℝ) < ((M : ℝ)+1)^r by linarith)

theorem box_height (ha : 2 ≤ a) (hs : scale a ≤ s) (hr : (r : ℝ)*scale a ≤ 2*s)
    (hM : M = ⌈exp s⌉₊) (hp : p ≠ 0) (hdeg : p.natDegree < r)
    (hc : ∀ i < r, |(p.coeff i : ℝ)| ≤ M) : weight a p ≤ 5*s := by
  have hA := scale_ge_one ha
  have hr₀ : 0 < r := by omega
  have hr' : (r : ℝ) ≤ 2*s := (le_mul_of_one_le_right (by positivity) hA).trans hr
  have hMM : (M : ℝ) ≤ 2 * exp s := by
    rw [hM]
    apply (Nat.ceil_lt_add_one (Real.exp_pos s).le).le.trans
    linarith [Real.one_le_exp_iff.mpr (by linarith : 0 ≤ s)]
  have h₂ := (bounded_coeff_mahler hdeg hc).trans
    (mul_le_mul_of_nonneg_left hMM (Nat.cast_nonneg (α := ℝ) r))
  have hh := Real.log_le_log (by linarith [int_mahler_lower hp]) h₂
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by norm_num) (by positivity), Real.log_exp] at hh
  have hd : (p.natDegree : ℝ)*scale a ≤ r*scale a :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hdeg.le) (by linarith)
  unfold weight
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2),
    Real.log_le_sub_one_of_pos (by positivity : 0 < (r : ℝ))]

theorem least_weight_lower (ha : 2 ≤ a) (hb : 2 ≤ b)
    (ht : scale a ≤ log (2*(b : ℝ))) (h : LeastRelation a b U p) :
    scale a / 2 ≤ weight a p := by
  have hA := scale_ge_one ha
  rcases Nat.eq_zero_or_pos p.natDegree with hd|hd
  · have he : p = C (p.coeff 0) := eq_C_of_natDegree_eq_zero hd
    have hp₀ : p.coeff 0 ≠ 0 := by
      intro hz
      exact h.ne (by simpa [hz] using he)
    have hdiv := h.divides
    conv_rhs at hdiv => arg 2; rw [he]
    rw [eval_C] at hdiv
    have hb₂ : (2 : ℝ) ≤ b := by exact_mod_cast hb
    have hdiv' : (b : ℤ) ∣ |p.coeff 0| := by
      rcases le_or_gt 0 (p.coeff 0) with h'|h'
      · rwa [abs_of_nonneg h']
      · rw [abs_of_neg h', dvd_neg]
        exact hdiv
    have hb' : (b : ℝ) ≤ |(p.coeff 0 : ℝ)| := by
      exact_mod_cast Int.le_of_dvd (abs_pos.mpr hp₀) hdiv'
    have hlead := int_leading_bound p
    rw [leadingCoeff, hd] at hlead
    have hm := Real.log_le_log (by positivity) (hb'.trans hlead)
    have hlog := Real.log_le_log (by positivity : 0 < 2*(b : ℝ))
      (by nlinarith : 2*(b : ℝ) ≤ (b : ℝ)^2)
    rw [Real.log_pow] at hlog
    push_cast at hlog
    unfold weight
    rw [hd, Nat.cast_zero, zero_mul]
    linarith
  · have hd' : (1 : ℝ) ≤ p.natDegree := by exact_mod_cast hd
    unfold weight
    linarith [le_mul_of_one_le_left (by linarith : 0 ≤ scale a) hd',
      Real.log_nonneg (int_mahler_lower h.ne)]

theorem short_relation (ha : 2 ≤ a) (hb : 2 ≤ b) (U : ℤ)
    (ht : scale a ≤ log (2*(b : ℝ))) :
    ∃ p : ℤ[X], LeastRelation a b U p ∧ scale a / 2 ≤ weight a p ∧
      weight a p ^ 2 ≤ 64 * log (2*(b : ℝ)) * scale a := by
  let t := log (2*(b : ℝ))
  let s := √(t*scale a)
  let r := ⌈s/scale a⌉₊
  let M := ⌈exp s⌉₊
  have hA := scale_ge_one ha
  have hpos : 0 < t*scale a := mul_pos (by unfold t; linarith) (by linarith)
  obtain ⟨hs,hr,h₁,h₂⟩ := box_geometry (s := s) (r := r) hA ht rfl rfl
  have hcard := box_cardinality (M := M) (by omega) h₁ rfl
  obtain ⟨g,hg₀,hdiv,hgd,hgc⟩ := integer_collision hr (by omega) hcard U
  have hw := box_height ha hs h₂ rfl hg₀ hgd hgc
  obtain ⟨p,h,hp⟩ := least_divisor hg₀ hdiv a
  have hlo := least_weight_lower ha hb ht h
  refine ⟨p,h,hlo,?_⟩
  have he : s^2 = t*scale a := Real.sq_sqrt hpos.le
  change weight a p ^ 2 ≤ 64 * t * scale a
  nlinarith [pow_le_pow_left₀ (by linarith : 0 ≤ weight a p) (hp.trans hw) 2]

end
end TwoStrips
