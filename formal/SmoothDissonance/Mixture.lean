import SmoothDissonance.PowerMean
import SmoothDissonance.Neighbors
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The moment estimate at a cut of the tree. The coarse law for a
word may spread over several coarse cubes. We use the probability
of all words contributing to a fine cube before taking a power. -/

open Finset
namespace SmoothDissonance.Mixture

variable {W I J K : Type*} [Fintype W] [Fintype I] [Fintype J] [Fintype K]

noncomputable def row {A : Type*} (a : W → ℝ) (v : W → A → ℝ) (i : A) : ℝ :=
  ∑ w, a w * v w i

noncomputable def contributors (a : W → ℝ) (v : W → J → ℝ) (j : J) : ℝ :=
  ∑ w ∈ univ.filter (fun w => 0 < v w j), a w

theorem row_nonneg {A : Type*} {a : W → ℝ} {v : W → A → ℝ}
    (ha : ∀ w, 0 ≤ a w) (hv : ∀ w i, 0 ≤ v w i) (i : A) :
    0 ≤ row a v i :=
  sum_nonneg fun w _ => mul_nonneg (ha w) (hv w i)

private theorem average_cap {q : ℝ} (hq : 1 < q)
    (p H : I → ℝ) (x y : ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hcap : 0 < y → ∀ i, 0 < p i → x ≤ H i) :
    x ^ (q-1) * y ^ q ≤ (∑ i, p i * H i ^ (q-1)) * y ^ q := by
  rcases hy.eq_or_lt with h | h
  · subst y
    simp [Real.zero_rpow (ne_of_gt (lt_trans zero_lt_one hq))]
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hy q)
  calc
    _ = ∑ i, p i * x ^ (q-1) := by rw [← sum_mul, hs, one_mul]
    _ ≤ _ := by
      apply sum_le_sum
      intro i _
      rcases (hp i).eq_or_lt with hi | hi
      · simp [← hi]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx (hcap h i hi)
        (sub_nonneg.mpr hq.le)) hi.le

/-- A mixture bound with no degree loss before the power q-1. -/
theorem power_cut (a : W → ℝ) (p : W → I → ℝ) (v : W → J → ℝ)
    (H : I → ℝ) {q B : ℝ} (hq : 1 < q) (ha : ∀ w, 0 ≤ a w)
    (hp : ∀ w i, 0 ≤ p w i) (hs : ∀ w, ∑ i, p w i = 1)
    (hv : ∀ w j, 0 ≤ v w j) (hH : ∀ i, 0 ≤ H i)
    (hcap : ∀ w j, 0 < v w j → ∀ i, 0 < p w i → contributors a v j ≤ H i)
    (hB : ∀ w, ∑ j, v w j ^ q ≤ B) :
    ∑ j, row a v j ^ q ≤ B * ∑ i, row a p i * H i ^ (q-1) := by
  let price (w : W) := ∑ i, p w i * H i ^ (q-1)
  have hprice (w : W) : 0 ≤ price w :=
    sum_nonneg fun i _ => mul_nonneg (hp w i) (Real.rpow_nonneg (hH i) _)
  calc
    _ ≤ ∑ j, ∑ w, a w * price w * v w j ^ q := by
      apply sum_le_sum
      intro j _
      have hcont : 0 ≤ contributors a v j := sum_nonneg fun w _ => ha w
      calc
        _ ≤ contributors a v j ^ (q-1) * ∑ w, a w * v w j ^ q :=
          PowerMean.weighted_rpow_on_support univ hq a (fun w => v w j)
            (fun w _ => ha w) (fun w _ => hv w j)
        _ ≤ _ := by
          rw [mul_sum]
          apply sum_le_sum
          intro w _
          rw [mul_left_comm, mul_assoc (a w) (price w)]
          exact mul_le_mul_of_nonneg_left
            (average_cap hq (p w) H _ _ (hp w) (hs w) hcont (hv w j) (hcap w j)) (ha w)
    _ ≤ ∑ w, a w * price w * B := by
      rw [sum_comm]
      apply sum_le_sum
      intro w _
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (hB w) (mul_nonneg (ha w) (hprice w))
    _ = _ := by
      rw [← sum_mul, mul_comm]
      congr 1
      simp only [price, row, mul_sum, sum_mul, mul_assoc]
      exact sum_comm

/-- Each column of the pullback table meets at most U source cubes.
The actual coarse cube is contained in a bounded-degree neighbour
table. No spatial disjointness or comparison of conditional laws is used. -/
theorem submultiplicative [DecidableEq I] (a : W → ℝ) (p : W → I → ℝ)
    (v : W → J → ℝ) (N : I → Finset I) (z : W → K → J → ℝ)
    {U D : ℕ} {q B : ℝ} (hq : 1 < q) (hD : 1 ≤ D) (hB : 0 ≤ B)
    (ha : ∀ w, 0 ≤ a w) (hp : ∀ w i, 0 ≤ p w i)
    (hs : ∀ w, ∑ i, p w i = 1)
    (hz : ∀ w l j, 0 ≤ z w l j) (hv : ∀ w j, v w j = ∑ l, z w l j)
    (hsparse : ∀ w j, (univ.filter fun l => z w l j ≠ 0).card ≤ U)
    (htail : ∀ w, ∑ l, (∑ j, z w l j) ^ q ≤ B)
    (hrow : ∀ i, (N i).card ≤ D)
    (hcol : ∀ l, (univ.filter fun i => l ∈ N i).card ≤ D)
    (hcap : ∀ w j, 0 < v w j → ∀ i, 0 < p w i →
      contributors a v j ≤ ∑ l ∈ N i, row a p l) :
    ∑ j, row a v j ^ q ≤ ((U:ℝ)*D) ^ (q-1) * B * ∑ i, row a p i ^ q := by
  have hm := row_nonneg ha hp
  have hv0 (w : W) (j : J) : 0 ≤ v w j := by
    rw [hv]
    exact sum_nonneg fun l _ => hz w l j
  have hlocal (w : W) : ∑ j, v w j ^ q ≤ (U:ℝ) ^ (q-1) * B := by
    simp only [hv]
    exact (PowerMean.sparse_matrix_rpow univ univ hq U (z w)
      (fun l _ j _ => hz w l j) (fun j _ => hsparse w j)).trans
      (mul_le_mul_of_nonneg_left (htail w) (Real.rpow_nonneg (by positivity) _))
  have hmain := power_cut a p v (fun i => ∑ l ∈ N i, row a p l)
    hq ha hp hs hv0 (fun _ => sum_nonneg fun l _ => hm l) hcap hlocal
  have hneigh := Neighbors.neighborMass_bound univ N (row a p) hD hq
    (fun i _ => hm i) (fun _ _ => subset_univ _) (fun i _ => hrow i) (fun l _ => hcol l)
  apply hmain.trans
  apply (mul_le_mul_of_nonneg_left hneigh (by positivity : 0 ≤ (U:ℝ) ^ (q-1) * B)).trans
  rw [Real.mul_rpow (by positivity : 0 ≤ (U:ℝ)) (by positivity : 0 ≤ (D:ℝ))]
  exact le_of_eq (by ring)

end SmoothDissonance.Mixture
