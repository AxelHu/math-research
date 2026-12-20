import TwoStrips.FiniteBound

/-!
# Change of variables on the root multiset and integral evaluations
-/

open Polynomial
open scoped Polynomial

namespace TwoStrips
noncomputable section

/-- The relevant relation between primitive representatives of the two
recurrences. Scalar content is free to change on either side. -/
def Related (a : ℕ) (p q : ℤ[X]) : Prop :=
  ∃ c : ℂ, c ≠ 0 ∧ ∀ z : ℂ,
    (complexPoly q).eval (a*z-1) = c * (complexPoly p).eval z

variable {a : ℕ} {p q : ℤ[X]}

theorem related_of_composition {d e : ℤ} (hd : d ≠ 0) (he : e ≠ 0)
    (hcomp : C d * q.comp (C (a : ℤ) * X - 1) = C e * p) : Related a p q := by
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd
  have he' : (e : ℂ) ≠ 0 := by exact_mod_cast he
  refine ⟨e/d, div_ne_zero he' hd', ?_⟩
  intro z
  have h := congrArg (fun F : ℤ[X] => (complexPoly F).eval z) hcomp
  simp [complexPoly, Polynomial.map_comp, eval_comp] at h
  rw [div_mul_eq_mul_div, eq_div_iff hd', mul_comm]
  exact h

/-- Root multiplicities are retained by using a product over a multiset. -/
theorem related_roots (ha : 0 < a) (hp : p.IsPrimitive) (h : Related a p q) :
    (complexPoly q).roots =
      (complexPoly p).roots.map (fun z : ℂ => (a : ℂ)*z-1) := by
  obtain ⟨c, hc, h⟩ := h
  let f := complexPoly p
  let s := f.roots
  let t := s.map (fun z : ℂ => (a : ℂ)*z-1)
  let b := c * f.leadingCoeff / (a : ℂ)^s.card
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hb : b ≠ 0 :=
    div_ne_zero (mul_ne_zero hc (leadingCoeff_ne_zero.mpr (complexPoly_ne_zero hp)))
      (pow_ne_zero _ ha')
  have heq : complexPoly q = C b * (t.map (fun z => X - C z)).prod := by
    apply Polynomial.funext
    intro y
    let x := (y+1)/(a : ℂ)
    have hy : (a : ℂ)*x-1 = y := by
      dsimp only [x]
      field_simp
      ring
    have hprod : (t.map (fun z => y-z)).prod =
        (a : ℂ)^s.card * (s.map (fun z => x-z)).prod := by
      simp only [t, Multiset.map_map, Function.comp_def]
      have hfun : (fun z : ℂ => y-((a : ℂ)*z-1)) =
          (fun z : ℂ => (a : ℂ)*(x-z)) := by
        funext z
        linear_combination -hy
      rw [hfun, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate]
    rw [← hy, h x, hy, eval_mul, eval_C, eval_multiset_prod]
    simp only [Multiset.map_map, Function.comp_def, eval_sub, eval_X, eval_C]
    rw [hprod, (IsAlgClosed.splits (complexPoly p)).eval_eq_prod_roots]
    change c * (f.leadingCoeff * (s.map (fun z => x-z)).prod) =
      (c * f.leadingCoeff / (a : ℂ)^s.card) *
        ((a : ℂ)^s.card * (s.map (fun z => x-z)).prod)
    field_simp
  rw [heq, roots_C_mul _ hb, roots_multiset_prod_X_sub_C]

theorem complex_degree (p : ℤ[X]) : (complexPoly p).natDegree = p.natDegree :=
  natDegree_map_eq_of_injective (f := Int.castRingHom ℂ) Int.cast_injective p

theorem root_count (p : ℤ[X]) : (complexPoly p).roots.card = p.natDegree :=
  ((IsAlgClosed.splits (complexPoly p)).natDegree_eq_card_roots).symm.trans (complex_degree p)

theorem related_degree (ha : 0 < a) (hp : p.IsPrimitive) (h : Related a p q) :
    q.natDegree = p.natDegree := by
  rw [← root_count q, related_roots ha hp h, Multiset.card_map, root_count]

theorem int_eval_norm {b : ℤ} (h : p.eval b ≠ 0) :
    1 ≤ ‖(complexPoly p).eval (b : ℂ)‖ := by
  have hh := Polynomial.eval_map_apply (p := p) (Int.castRingHom ℂ) b
  change 1 ≤ ‖(p.map (Int.castRingHom ℂ)).eval ((Int.castRingHom ℂ) b)‖
  rw [hh]
  change 1 ≤ ‖((p.eval b : ℤ) : ℂ)‖
  rw [Complex.norm_intCast, ← Int.cast_abs]
  exact_mod_cast Int.one_le_abs h

theorem leading_norm (hp : p.IsPrimitive) : 1 ≤ ‖(complexPoly p).leadingCoeff‖ := by
  have hh : (complexPoly p).leadingCoeff = (p.leadingCoeff : ℂ) :=
    leadingCoeff_map_of_injective (f := Int.castRingHom ℂ) Int.cast_injective p
  rw [hh, Complex.norm_intCast, ← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (leadingCoeff_ne_zero.mpr hp.ne_zero)

theorem mahler_ge_one (hp : p.IsPrimitive) : 1 ≤ (complexPoly p).mahlerMeasure :=
  (leading_norm hp).trans (complexPoly p).leading_coeff_le_mahlerMeasure

theorem eval_norm_eq (f : ℂ[X]) (x : ℂ) :
    ‖f.eval x‖ = ‖f.leadingCoeff‖ * (f.roots.map (fun u => ‖x-u‖)).prod := by
  rw [(IsAlgClosed.splits f).eval_eq_prod_roots, norm_mul]
  congr 1
  induction f.roots using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih]

end
end TwoStrips
