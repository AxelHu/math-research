import HighDegree.Coefficients

/-!
# Pulling back a univariate polynomial along a rational function

Use one extra power of the denominator to keep the empty list uniform.
-/

namespace HighDegree.Coefficients

open Polynomial

def product (p : ℕ) : Coeffs → Coeffs
  | [] => [1]
  | t :: ts => times [p-t,1] (product p ts)

def lift (a b : Coeffs) : Coeffs → Coeffs × Coeffs
  | [] => ([],[1])
  | t :: ts =>
    let r := lift a b ts
    let d := times a r.2
    (plus (scale t d) (times b r.1), d)

variable {K : Type*} [Field K] {p : ℕ} [CharP K p]

theorem product_poly (ts : Coeffs) (h : ∀ t ∈ ts, t ≤ p) :
    poly K (product p ts) = (ts.map (fun t : ℕ => X - C (t : K))).prod := by
  induction ts with
  | nil => simp [product,poly]
  | cons t ts ih =>
    rw [product,poly_times,ih (fun u hu => h u (List.mem_cons_of_mem t hu)),List.map_cons,
      List.prod_cons]
    congr 1
    simp [poly,Nat.cast_sub (h t (by simp))]
    ring

omit [CharP K p] in
theorem lift_eval (a b s : Coeffs) (x y : K)
    (h : (poly K b).eval x = (poly K a).eval x * y) :
    (poly K (lift a b s).1).eval x = (poly K a).eval x ^ s.length * (poly K s).eval y ∧
    (poly K (lift a b s).2).eval x = (poly K a).eval x ^ s.length := by
  induction s with
  | nil => simp [lift, poly]
  | cons t ts ih =>
    simp only [lift,poly_plus,poly_scale,poly_times,eval_add,eval_mul,eval_C,ih.1,ih.2,
      List.length_cons,pow_succ,h]
    rw [poly,eval_add,eval_C,eval_mul,eval_X]
    constructor <;> ring

theorem recover_point (hp : 0 < p) (a b r j q : Coeffs)
    (hc : same p (lift a b r).1
      (plus (0 :: (lift a b r).2) (times q j)) = true)
    (x : K) (hx : (poly K j).eval x = 0) (ha : (poly K a).eval x ≠ 0) :
    (poly K r).eval ((poly K b).eval x / (poly K a).eval x) = x := by
  have h := lift_eval a b r x ((poly K b).eval x / (poly K a).eval x)
    (mul_div_cancel₀ _ ha).symm
  have he := congruent K hp hc
  apply mul_left_cancel₀ (pow_ne_zero r.length ha)
  rw [← h.1,he,poly_plus,poly_times,poly]
  simp [hx,h.2,mul_comm]

end HighDegree.Coefficients
