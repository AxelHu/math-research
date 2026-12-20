import TwoStrips.LiftRecurrence

/-!
# The transformed polynomial and its coefficient bounds
-/

open Polynomial Real
open scoped Polynomial

namespace TwoStrips
noncomputable section

variable {r a : ℕ} {p q : ℤ[X]} {s : ℤ}

theorem coeff_mass_bound (hdeg : p.natDegree = r) :
    coeffMass r 1 p ≤ 2^r * (complexPoly p).mahlerMeasure := by
  unfold coeffMass
  have hsum : (∑ u ∈ Finset.range (r+1), (r.choose u : ℝ)) = 2^r := by
    exact_mod_cast Nat.sum_range_choose r
  rw [← hsum, Finset.sum_mul]
  refine Finset.sum_le_sum fun u _ => ?_
  have h := (complexPoly p).norm_coeff_le_choose_mul_mahlerMeasure u
  rw [complex_degree, hdeg] at h
  simpa [complexPoly, Complex.norm_intCast] using h

theorem coeff_mass_scaled (r : ℕ) (s : ℤ) (q : ℤ[X]) :
    coeffMass r s q = coeffMass r 1 (C s * q) := by
  simp [coeffMass]

def Transformed (a : ℕ) (p q : ℤ[X]) : Prop :=
  q.comp (C (a : ℤ) * X - 1) = C ((a : ℤ)^p.natDegree) * p

theorem Transformed.related (ha : 0 < a) (h : Transformed a p q) : Related a p q := by
  apply related_of_composition (by norm_num : (1 : ℤ) ≠ 0)
    (by positivity : (a : ℤ)^p.natDegree ≠ 0)
  simpa [Transformed] using h

theorem Transformed.primitive_part (ha : 0 < a) (hs : s ≠ 0)
    (h : Transformed a p (C s * q)) : Related a p q := by
  apply related_of_composition hs (by positivity : (a : ℤ)^p.natDegree ≠ 0)
  simpa [Transformed, mul_comp] using h

theorem Transformed.leading (ha : 0 < a) (hp : p.IsPrimitive) (h : Transformed a p q) :
    q.leadingCoeff = p.leadingCoeff := by
  have hd := related_degree ha hp (h.related ha)
  have hlt : (1 : ℤ[X]).natDegree < (C (a : ℤ) * X).natDegree := by
    rw [natDegree_one, natDegree_C_mul_X _ (by positivity)]
    decide
  have h₁ : (C (a : ℤ) * X - 1).natDegree ≠ 0 := by
    rw [natDegree_sub_eq_left_of_natDegree_lt hlt, natDegree_C_mul_X _ (by positivity)]
    decide
  have h₂ : (C (a : ℤ) * X - 1).leadingCoeff = (a : ℤ) := by
    rw [leadingCoeff_sub_of_degree_lt (degree_lt_degree hlt),
      leadingCoeff_mul, leadingCoeff_C, leadingCoeff_X, mul_one]
  have he := congrArg Polynomial.leadingCoeff h
  rw [leadingCoeff_comp h₁, h₂, leadingCoeff_mul, leadingCoeff_C, hd, mul_comm] at he
  exact mul_left_cancel₀ (by positivity : (a : ℤ)^p.natDegree ≠ 0) he

theorem transformed_root (a : ℕ) (u : ℂ) :
    max 1 ‖(a : ℂ)*u-1‖ ≤ ((a : ℝ)+1)*max 1 ‖u‖ := by
  have h := norm_sub_le ((a : ℂ)*u) 1
  rw [norm_mul, Complex.norm_natCast, norm_one] at h
  have h₁ : 1 ≤ max 1 ‖u‖ := le_max_left _ _
  have h₂ := mul_le_mul_of_nonneg_left (le_max_right 1 ‖u‖) (Nat.cast_nonneg (α := ℝ) a)
  exact max_le (h₁.trans (le_mul_of_one_le_left (by positivity) (by linarith))) (by linarith)

theorem Transformed.mahler_bound (ha : 0 < a) (hp : p.IsPrimitive)
    (h : Transformed a p q) :
    (complexPoly q).mahlerMeasure ≤
      ((a : ℝ)+1)^p.natDegree * (complexPoly p).mahlerMeasure := by
  have hl : (complexPoly q).leadingCoeff = (complexPoly p).leadingCoeff := by
    unfold complexPoly
    rw [leadingCoeff_map_of_injective (f := Int.castRingHom ℂ) Int.cast_injective,
      leadingCoeff_map_of_injective (f := Int.castRingHom ℂ) Int.cast_injective, h.leading ha hp]
  have hs := Multiset.prod_map_le_prod_map₀ (s := (complexPoly p).roots)
    (fun u => max 1 ‖(a : ℂ)*u-1‖)
    (fun u => ((a : ℝ)+1)*max 1 ‖u‖)
    (fun _ _ => by positivity) (fun u _ => transformed_root a u)
  rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, root_count] at hs
  rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots,
    mahlerMeasure_eq_leadingCoeff_mul_prod_roots (complexPoly p),
    related_roots ha hp (h.related ha), Multiset.map_map, hl, mul_left_comm]
  simp only [Function.comp_def]
  exact mul_le_mul_of_nonneg_left hs (norm_nonneg _)

theorem height_scalar (ha : 2 ≤ a) :
    2*((a : ℝ)+1) ≤ exp (2*scale a) := by
  unfold scale
  split
  next h =>
    subst a
    rw [two_mul (1 : ℝ), Real.exp_add]
    norm_num
    nlinarith [Real.exp_one_gt_d9]
  next h =>
    have ha' : (3 : ℝ) ≤ a := by exact_mod_cast (show 3 ≤ a by omega)
    rw [two_mul (log a), Real.exp_add, Real.exp_log (by positivity)]
    nlinarith

theorem common_height (ha : 2 ≤ a) (hp : p.IsPrimitive) (hdeg : p.natDegree = r)
    (h : Transformed a p (C s * q)) :
    coeffMass r 1 p ≤ exp (2*weight a p) ∧ coeffMass r s q ≤ exp (2*weight a p) := by
  have hh := h.mahler_bound (by omega) hp
  have hd := (related_degree (by omega) hp (h.related (by omega))).trans hdeg
  rw [hdeg] at hh
  have hm := mahler_ge_one hp
  have he : 2^r * (((a : ℝ)+1)^r * (complexPoly p).mahlerMeasure) ≤ exp (2*weight a p) := by
    rw [← mul_assoc, ← mul_pow]
    apply le_trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (height_scalar ha) r) (by linarith))
    rw [← Real.exp_nat_mul, ← Real.exp_log (by linarith : 0 < (complexPoly p).mahlerMeasure),
      ← Real.exp_add, Real.exp_le_exp]
    unfold weight
    rw [hdeg]
    linarith [Real.log_nonneg hm]
  constructor
  · apply (coeff_mass_bound hdeg).trans
    apply le_trans _ he
    exact mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left (by linarith) (one_le_pow₀ (by linarith))) (by positivity)
  · rw [coeff_mass_scaled]
    exact (coeff_mass_bound hd).trans ((mul_le_mul_of_nonneg_left hh (by positivity)).trans he)

end
end TwoStrips
