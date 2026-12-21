import ConicDetection.Normalize

/-!
# Reading off the internal cells

The scalar cell equation is valid after translation for each nonzero
witness. The same two-point elimination works for layouts I and J.
-/

namespace ConicDetection.Four

variable {F : Type*} [Field F] {l : Layout} {q : Sites F} {s : F} {h : Fin 3 → F}

theorem Good.a0 (h : Good q) : q.a ≠ 0 :=
  h.affine (i := 2) (j := 0) (by decide)

theorem Good.a1 (h : Good q) : q.a ≠ 1 :=
  h.affine (i := 2) (j := 1) (by decide)

theorem Good.ab (h : Good q) : q.a ≠ q.b :=
  h.affine (i := 2) (j := 3) (by decide)

theorem Good.ac (h : Good q) : q.a ≠ q.c :=
  h.affine (i := 2) (j := 4) (by decide)

theorem Good.ad (h : Good q) : q.a ≠ q.d :=
  h.affine (i := 2) (j := 5) (by decide)

theorem Good.ae (h : Good q) : q.a ≠ q.e :=
  h.affine (i := 2) (j := 6) (by decide)

theorem Good.b0 (h : Good q) : q.b ≠ 0 :=
  h.affine (i := 3) (j := 0) (by decide)

theorem Good.b1 (h : Good q) : q.b ≠ 1 :=
  h.affine (i := 3) (j := 1) (by decide)

theorem Good.bc (h : Good q) : q.b ≠ q.c :=
  h.affine (i := 3) (j := 4) (by decide)

theorem Good.bd (h : Good q) : q.b ≠ q.d :=
  h.affine (i := 3) (j := 5) (by decide)

theorem Good.be (h : Good q) : q.b ≠ q.e :=
  h.affine (i := 3) (j := 6) (by decide)

theorem Good.c0 (h : Good q) : q.c ≠ 0 :=
  h.affine (i := 4) (j := 0) (by decide)

theorem Good.c1 (h : Good q) : q.c ≠ 1 :=
  h.affine (i := 4) (j := 1) (by decide)

theorem Good.cd (h : Good q) : q.c ≠ q.d :=
  h.affine (i := 4) (j := 5) (by decide)

theorem Good.ce (h : Good q) : q.c ≠ q.e :=
  h.affine (i := 4) (j := 6) (by decide)

theorem Good.d0 (h : Good q) : q.d ≠ 0 :=
  h.affine (i := 5) (j := 0) (by decide)

theorem Good.d1 (h : Good q) : q.d ≠ 1 :=
  h.affine (i := 5) (j := 1) (by decide)

theorem Good.de (h : Good q) : q.d ≠ q.e :=
  h.affine (i := 5) (j := 6) (by decide)

theorem Good.e0 (h : Good q) : q.e ≠ 0 :=
  h.affine (i := 6) (j := 0) (by decide)

theorem Good.e1 (h : Good q) : q.e ≠ 1 :=
  h.affine (i := 6) (j := 1) (by decide)

/-- The matching equation in a cell whose two row indices are positive. -/
theorem cell (hm : Fits l q s h) (r : Fin 7) (i j : Fin 3)
    (he : forward l r.succ i.succ = j.succ) :
    h i * (q.aff r - q.aff (leftPair l i).1) * (q.aff r - q.aff (leftPair l i).2) =
      s * q.aff r + h j * (q.aff r - q.aff (rightPair j).1) * (q.aff r - q.aff (rightPair j).2) := by
  have H := hm r.succ i.succ
  rw [he] at H
  simp only [Sites.pts, inputs, outputs, Fin.cons_succ, map_smul, map_add,
    poly, eval_chord, smul_eq_mul] at H
  have hs : eval (some (q.aff r)) (axis s) = s * q.aff r := by simp [axis]
  rw [hs] at H
  simpa only [mul_assoc] using H

/-- Eliminate the second row coefficient at two roots, retaining the
first. The factors t-m and t-n in the first row can occur in either order. -/
theorem interpolate {m n a b c x y : F} (hbc : b ≠ c)
    (hb : x*(b-m)*(b-n) = s*b + y*(b-m)*(b-a))
    (hc : x*(c-m)*(c-n) = s*c + y*(c-m)*(c-a)) :
    x*(a-n)*(b-m)*(c-m) = s*(b*c-a*m) := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr hbc.symm)
  linear_combination (c-a)*(c-m) * hb - (b-a)*(b-m) * hc

/-- The two opposite cells agree up to a common leading coefficient. -/
theorem equal_product {a b c x : F} (hx : x ≠ 0)
    (h : x*(0-b)*(0-c) = s*0 + x*(0-1)*(0-a)) : a = b*c := by
  apply mul_left_cancel₀ hx
  linear_combination -h

end ConicDetection.Four
