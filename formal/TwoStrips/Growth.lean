import TwoStrips.RelatedRoots

/-!
# Joint Mahler growth for the two coordinate directions

A slightly weaker rational constant 4/5 in the critical estimate gives
an entirely algebraic scalar proof. The root multiset counts repetitions.
-/

open Polynomial Real
open scoped Polynomial

namespace TwoStrips
noncomputable section

theorem cubic_bound {x y t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t)
    (hs : x^2 + y^2 ≤ 4*t^2) :
    x * y^2 ≤ (16/5)*t^3 := by
  have h1 := mul_le_mul_of_nonneg_left hs hx
  have h2 := mul_nonneg (sq_nonneg (x - (7/6)*t)) (by positivity : 0 ≤ x + (7/3)*t)
  have h3 := mul_nonneg hx (sq_nonneg t)
  have h4 := pow_nonneg ht 3
  linarith

theorem critical_root (u : ℂ) :
    ‖1-(2*u-1)‖ * ‖0-u‖^2 ≤
      (4/5) * (max 1 ‖2*u-1‖)^3 := by
  let v := 2*u-1
  let t := max 1 ‖v‖
  have ht : 1 ≤ t := le_max_left _ _
  have hvt : ‖v‖ ≤ t := le_max_right _ _
  have hid := parallelogram_law_with_norm ℝ (1 : ℂ) v
  rw [norm_one] at hid
  have hsum : ‖1-v‖^2 + ‖1+v‖^2 ≤ 4*t^2 := by
    nlinarith [norm_nonneg v]
  have h := cubic_bound (norm_nonneg (1-v)) (by linarith : 0 ≤ t) hsum
  rw [show 1+v = 2*u by dsimp [v]; ring, Complex.norm_mul] at h
  norm_num at h
  rw [zero_sub, norm_neg]
  change ‖1-v‖ * ‖u‖^2 ≤ (4/5)*t^3
  linarith

theorem critical_root_product (s : Multiset ℂ) :
    (s.map (fun u => ‖1-(2*u-1)‖)).prod * (s.map (fun u => ‖0-u‖)).prod^2 ≤
      (4/5)^s.card * (s.map (fun u => max 1 ‖2*u-1‖)).prod^3 := by
  have h := Multiset.prod_map_le_prod_map₀ (s := s)
    (fun u => ‖1-(2*u-1)‖ * ‖0-u‖^2)
    (fun u => (4/5) * (max 1 ‖2*u-1‖)^3)
    (fun _ _ => by positivity) (fun u _ => critical_root u)
  simpa only [Multiset.prod_map_mul, Multiset.prod_map_pow,
    Multiset.map_const', Multiset.prod_replicate] using h

variable {p q : ℤ[X]}

theorem critical_mahler_product (hp : p.IsPrimitive) (hq : q.IsPrimitive)
    (hrel : Related 2 p q) (hzero : p.eval 0 ≠ 0) (hone : p.eval 1 ≠ 0) :
    1 ≤ (4/5)^p.natDegree * (complexPoly q).mahlerMeasure^3 *
        (complexPoly p).mahlerMeasure^2 := by
  have hf : 1 ≤ ‖(complexPoly p).eval 0‖ := by
    simpa using int_eval_norm (b := 0) hzero
  have hg : 1 ≤ ‖(complexPoly q).eval 1‖ := by
    have hq1 : q.eval 1 ≠ 0 := by
      intro hq0
      obtain ⟨c, hc, heq⟩ := hrel
      have he := heq 1
      have hp1 : (complexPoly p).eval 1 ≠ 0 := by
        have hpos : 1 ≤ ‖(complexPoly p).eval 1‖ := by
          simpa using int_eval_norm (b := 1) hone
        exact norm_pos_iff.mp (by linarith)
      have he0' : (complexPoly q).eval 1 = 0 := by
        simp [complexPoly, hq0]
      norm_num [he0'] at he
      exact he.elim hc hp1
    simpa using int_eval_norm (b := 1) hq1
  have hl := one_le_mul_of_one_le_of_one_le hg (one_le_pow₀ hf (n := 2))
  have hroots := related_roots (by decide : 0 < 2) hp hrel
  norm_num at hroots
  have hprod := critical_root_product (complexPoly p).roots
  rw [root_count] at hprod
  rw [eval_norm_eq, eval_norm_eq, hroots, Multiset.map_map] at hl
  simp only [Function.comp_def] at hl
  have hq3 : ‖(complexPoly q).leadingCoeff‖ ≤ ‖(complexPoly q).leadingCoeff‖^3 :=
    le_self_pow₀ (leading_norm hq) (by decide)
  have hpl := (complexPoly p).leading_coeff_le_mahlerMeasure
  rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots (complexPoly q), hroots,
    Multiset.map_map]
  simp only [Function.comp_def]
  let f := complexPoly p
  let g := complexPoly q
  calc
    1 ≤ _ := hl
    _ = ‖g.leadingCoeff‖ * ‖f.leadingCoeff‖^2 *
        ((f.roots.map (fun u => ‖1-(2*u-1)‖)).prod *
          (f.roots.map (fun u => ‖0-u‖)).prod^2) := by dsimp [f,g]; ring
    _ ≤ ‖g.leadingCoeff‖^3 * f.mahlerMeasure^2 *
        ((4/5)^p.natDegree * (f.roots.map (fun u => max 1 ‖2*u-1‖)).prod^3) := by
      apply mul_le_mul _ hprod
      · exact mul_nonneg (Multiset.prod_map_nonneg (fun _ _ => norm_nonneg _)) (sq_nonneg _)
      · positivity
      · exact mul_le_mul hq3 (pow_le_pow_left₀ (norm_nonneg _) hpl _)
          (sq_nonneg _) (by positivity)
    _ = _ := by dsimp [f,g]; ring

theorem contracting_root {a : ℕ} (ha : 0 < a) (u : ℂ) :
    ‖0-u‖ ≤ (2/(a : ℝ)) * max 1 ‖(a : ℂ)*u-1‖ := by
  let v := (a : ℂ)*u-1
  have htriangle : ‖(a : ℂ)*u‖ ≤ ‖v‖+‖(1 : ℂ)‖ := by
    simpa [v] using norm_add_le v (1 : ℂ)
  rw [norm_mul, Complex.norm_natCast, norm_one] at htriangle
  rw [zero_sub, norm_neg, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  change ‖u‖ * (a : ℝ) ≤ 2 * max 1 ‖v‖
  linarith [le_max_left 1 ‖v‖, le_max_right 1 ‖v‖]

theorem contracting_mahler_product {a : ℕ} (ha : 0 < a)
    (hp : p.IsPrimitive) (hq : q.IsPrimitive) (hrel : Related a p q)
    (hzero : p.eval 0 ≠ 0) :
    1 ≤ (2/(a : ℝ))^p.natDegree * (complexPoly q).mahlerMeasure *
        (complexPoly p).mahlerMeasure := by
  have hf : 1 ≤ ‖(complexPoly p).eval 0‖ := by
    simpa using int_eval_norm (b := 0) hzero
  have hs := Multiset.prod_map_le_prod_map₀ (s := (complexPoly p).roots)
    (fun u => ‖0-u‖) (fun u => (2/(a : ℝ)) * max 1 ‖(a : ℂ)*u-1‖)
    (fun _ _ => norm_nonneg _) (fun u _ => contracting_root ha u)
  rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate,
    root_count] at hs
  rw [eval_norm_eq] at hf
  rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots (complexPoly q),
    related_roots ha hp hrel, Multiset.map_map]
  simp only [Function.comp_def]
  have hpl := (complexPoly p).leading_coeff_le_mahlerMeasure
  let f := complexPoly p
  let g := complexPoly q
  calc
    1 ≤ _ := hf
    _ ≤ ‖g.leadingCoeff‖ * f.mahlerMeasure *
          ((2/(a : ℝ))^p.natDegree * (f.roots.map (fun u => max 1 ‖(a : ℂ)*u-1‖)).prod) := by
      apply mul_le_mul _ hs
      · exact Multiset.prod_map_nonneg (fun _ _ => norm_nonneg _)
      · exact mul_nonneg (norm_nonneg _) (zero_le_one.trans (mahler_ge_one hp))
      · exact hpl.trans (le_mul_of_one_le_left (by linarith [mahler_ge_one hp])
          (leading_norm hq))
    _ = _ := by dsimp [f,g]; ring

def scale (a : ℕ) : ℝ := if a = 2 then 1 else log a

def weight (a : ℕ) (p : ℤ[X]) : ℝ :=
  p.natDegree * scale a + log (complexPoly p).mahlerMeasure

theorem log_two_div {a : ℕ} (ha : 3 ≤ a) :
    log (2/(a : ℝ)) ≤ -log a/3 := by
  have ha' : (3 : ℝ) ≤ a := by exact_mod_cast ha
  have hpow : (2 : ℝ)^3 ≤ (a : ℝ)^2 := by nlinarith
  have h := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow, Real.log_pow] at h
  rw [Real.log_div (by norm_num) (by positivity)]
  push_cast at h
  linarith

/-- A common logarithmic lower bound in both regimes, with an explicit
absolute factor. There is no assumption on the multiplicities of roots. -/
theorem joint_growth {a : ℕ} (ha : 2 ≤ a)
    (hp : p.IsPrimitive) (hq : q.IsPrimitive) (hrel : Related a p q)
    (hzero : p.eval 0 ≠ 0) (hone : a = 2 → p.eval 1 ≠ 0) :
    weight a p ≤ 26 * max (log (complexPoly p).mahlerMeasure)
        (log (complexPoly q).mahlerMeasure) := by
  have hpM := mahler_ge_one hp
  have hqM := mahler_ge_one hq
  have hp0 : 0 < (complexPoly p).mahlerMeasure := by linarith
  have hq0 : 0 < (complexPoly q).mahlerMeasure := by linarith
  have h₁ := le_max_left (log (complexPoly p).mahlerMeasure)
    (log (complexPoly q).mahlerMeasure)
  have h₂ := le_max_right (log (complexPoly p).mahlerMeasure)
    (log (complexPoly q).mahlerMeasure)
  unfold weight scale
  split
  next h =>
    subst a
    have hlog := Real.log_nonneg (critical_mahler_product hp hq hrel hzero (hone rfl))
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      Real.log_pow] at hlog
    have hc := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4/5)
    have hb := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) p.natDegree)
    push_cast at hlog
    linarith
  next h =>
    have h3 : 3 ≤ a := by omega
    have ha0 : 0 < a := by omega
    have hlog := Real.log_nonneg (contracting_mahler_product ha0 hp hq hrel hzero)
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlog
    have hb := mul_le_mul_of_nonneg_left (log_two_div h3)
      (Nat.cast_nonneg (α := ℝ) p.natDegree)
    linarith [Real.log_nonneg hpM]

end
end TwoStrips
