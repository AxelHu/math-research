module

public import FourAlgebra.Invertible

@[expose] public section

/-!
# Alternation of the second form

The signs and the unequal reverse exponents are checked over the integers
with a common denominator. In particular, alternation is proved before
reduction to an even modulus.
-/

namespace FourAlgebra

open Matrix

variable {n : ℕ}

abbrev PairVec (n : ℕ) := Side → Fin n → ℤ

def side (H : Mat n) (x y : PairVec n) : ℤ :=
  x 0 ⬝ᵥ (H *ᵥ y 0) - x 1 ⬝ᵥ (H *ᵥ y 1)

def weighted (H : Mat n) (x y : Raw n) : ℤ :=
  ∑ i, weight i * side H (x i) (y i)

def run (X : Block n) (x : PairVec n) : PairVec n :=
  fun a => ∑ b, X a b *ᵥ x b

/-- With H² = -I this is the ordinary adjoint H⁻¹ Aᵀ H. -/
def adjoint (H A : Mat n) : Mat n := -H * Aᵀ * H

theorem adjoint_identity {H : Mat n} (hs : H * H = -1) (A : Mat n) :
    Aᵀ * H = H * adjoint H A := by
  rw [adjoint, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_neg, hs,
      neg_neg, Matrix.one_mul]

theorem pair_weighted (H : Mat n) (u v : Raw n) :
    pairing H (reduce u) (reduce v) = ((weighted H u v : ℤ) : Phase) := by
  rw [pair_raw, weighted, Int.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [embed_cast, Fin.sum_univ_two]
  simp [sign, side, sub_eq_add_neg]

theorem side_skew {H : Mat n} (hh : Hᵀ = -H) (u v : PairVec n) :
    side H u v = -side H v u := by
  have h (x y : Fin n → ℤ) : x ⬝ᵥ (H *ᵥ y) = -(y ⬝ᵥ (H *ᵥ x)) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hh, Matrix.neg_mulVec,
      neg_dotProduct, dotProduct_comm]
  unfold side
  rw [h (u 0), h (u 1)]
  abel

theorem weighted_skew {H : Mat n} (hh : Hᵀ = -H) (u v : Raw n) :
    weighted H u v = -weighted H v u := by
  unfold weighted
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [side_skew hh, mul_neg]

theorem run_twice (A : Mat n) (x : PairVec n) (a : Side) :
    run (twice A) x a = A *ᵥ x a := by
  unfold run twice
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    simp [Matrix.diagonal_apply_ne _ (Ne.symm hb)]
  · simp

theorem run_scale (X : Block n) (x : PairVec n) (k : ℤ) :
    run (k • X) x = k • run X x := by
  funext a
  simp only [run, Matrix.smul_apply, Matrix.smul_mulVec, Pi.smul_apply, Finset.smul_sum]

theorem side_rotate (H : Mat n) (x y : PairVec n) :
    side H (run (rot n) x) y = side H x (run (rot n) y) := by
  simp [side, run, rot, Matrix.neg_mulVec, Matrix.mulVec_neg,
    Matrix.mulVec_add, add_dotProduct, dotProduct_add]
  abel

theorem side_twice {H : Mat n} (hs : H * H = -1) (A : Mat n) (x y : PairVec n) :
    side H (run (twice A) x) y = side H x (run (twice (adjoint H A)) y) := by
  have h (u v : Fin n → ℤ) : (A *ᵥ u) ⬝ᵥ (H *ᵥ v) =
      u ⬝ᵥ (H *ᵥ (adjoint H A *ᵥ v)) := by
    rw [Matrix.mulVec_mulVec, ← adjoint_identity hs, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec u, Matrix.vecMul_transpose]
  simp only [side, run_twice, h]

theorem weight_swap {i j : Site} (hij : i < j) (k : ℕ) :
    weight i * 2 ^ k = weight j * 2 ^ (height j - height i + k) := by
  have hv : i.val < j.val := hij
  unfold weight
  rw [← pow_add, ← pow_add]
  congr 1
  unfold height
  omega

theorem side_scale_left (H : Mat n) (x y : PairVec n) (k : ℤ) :
    side H (k • x) y = k * side H x y := by
  simp only [side, Pi.smul_apply, smul_dotProduct]
  change k * _ - k * _ = k * (_ - _)
  rw [mul_sub]

theorem side_scale_right (H : Mat n) (x y : PairVec n) (k : ℤ) :
    side H x (k • y) = k * side H x y := by
  simp only [side, Pi.smul_apply, Matrix.mulVec_smul, dotProduct_smul]
  change k * _ - k * _ = k * (_ - _)
  rw [mul_sub]

def transport (H : Mat n) (U : Site → Site → Mat n) : System n :=
  model U (fun i j => adjoint H (U i j))

theorem transport_side {H : Mat n} (hh : Hᵀ = -H) (hs : H * H = -1)
    (U : Site → Site → Mat n) (i j : Site) (x y : PairVec n) :
    weight i * side H (run (transport H U i j) x) y =
    weight j * side H x (run (transport H U j i) y) := by
  have he {i j : Site} (h : i < j) (u v : PairVec n) :
      weight i * side H (run (transport H U i j) u) v =
      weight j * side H u (run (transport H U j i) v) := by
    simp only [transport, model, Matrix.of_apply, ite_eq_right (ne_of_lt h),
      ite_eq_right (ne_of_gt h), ite_eq_left h, ite_eq_right (not_lt_of_ge h.le),
      run_scale, side_scale_left, side_scale_right, side_twice hs, ← mul_assoc,
      weight_swap h]
  rcases lt_trichotomy i j with h|h|h
  · exact he h x y
  · subst j
    simp [transport, model, side_rotate]
  · rw [side_skew hh, side_skew hh x, mul_neg, mul_neg, he h]

theorem weighted_eval_left (H : Mat n) (T : System n) (x y : Raw n) :
    weighted H (eval T x) y =
      ∑ i, ∑ j, weight i * side H (run (T i j) (x j)) (y i) := by
  unfold weighted
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [side, eval, run, sum_dotProduct, ← Finset.sum_sub_distrib, Finset.mul_sum]

theorem weighted_eval {H : Mat n} (hh : Hᵀ = -H) (hs : H * H = -1)
    (U : Site → Site → Mat n) (x y : Raw n) :
    weighted H (eval (transport H U) x) y = weighted H x (eval (transport H U) y) := by
  rw [weighted_skew hh x, weighted_eval_left, weighted_eval_left,
    Finset.sum_comm (f := fun i j =>
      weight i * side H (run (transport H U i j) (x j)) (y i)),
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [transport_side hh hs, side_skew hh (x j), mul_neg]

theorem pairing_alternating {H : Mat n} (hh : Hᵀ = -H) (x : Space n) :
    pairing H x x = 0 := by
  let u := rep x
  have h : weighted H u u = 0 := by
    have he := weighted_skew hh u u
    omega
  rw [← reduce_rep x, pair_weighted]
  change ((weighted H u u : ℤ) : Phase) = 0
  rw [h, Int.cast_zero]

theorem transport_alternating {H : Mat n} (hh : Hᵀ = -H) (hs : H * H = -1)
    {U : Site → Site → Mat n} {g : Operator n} (hg : Represents (transport H U) g)
    (x : Space n) : pairing H (g x) x = 0 := by
  let u := rep x
  have h : weighted H (eval (transport H U) u) u = 0 := by
    have he := weighted_eval hh hs U u u
    have hk := weighted_skew hh (eval (transport H U) u) u
    omega
  rw [← reduce_rep x, ← hg, pair_weighted]
  change ((weighted H (eval (transport H U) u) u : ℤ) : Phase) = 0
  rw [h, Int.cast_zero]

theorem transport_adjoint {H : Mat n} (hh : Hᵀ = -H) (hs : H * H = -1)
    {U : Site → Site → Mat n} {g : Operator n} (hg : Represents (transport H U) g)
    (x y : Space n) : pairing H (g x) y = pairing H x (g y) := by
  rw [← reduce_rep x, ← reduce_rep y, ← hg, ← hg, pair_weighted, pair_weighted,
    weighted_eval hh hs]

end FourAlgebra
