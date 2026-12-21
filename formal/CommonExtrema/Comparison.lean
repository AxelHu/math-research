import CommonExtrema.Profile

/-!
# Prefix comparison without differentiating the budget

In a prefix ending in y i every preceding mass is at most half the
nonroot total. The change in the Euclidean norm of the prefix is at
most three quarters of the change in its sum.
-/

open Finset
noncomputable section

namespace CommonExtrema

theorem total_mono {x : ℕ → ℝ} {k n : ℕ}
    (hx : ∀ i < n, 0 ≤ x i) (hkn : k ≤ n) : total x k ≤ total x n :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hkn)
    (fun i hi _ => hx i (Finset.mem_range.mp hi))

theorem mass_le_total {x : ℕ → ℝ} {i n : ℕ}
    (hx : ∀ j < n, 0 ≤ x j) (hi : i < n) : x i ≤ total x n :=
  Finset.single_le_sum (f := x) (fun j hj => hx j (Finset.mem_range.mp hj))
    (Finset.mem_range.mpr hi)

theorem area_le_sq_total {x : ℕ → ℝ} {n : ℕ} (hx : ∀ j < n, 0 ≤ x j) :
    area x n ≤ (total x n)^2 := by
  rw [pow_two, total, Finset.sum_mul]
  exact Finset.sum_le_sum (fun i hi => by
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left (mass_le_total hx (Finset.mem_range.mp hi))
      (hx i (Finset.mem_range.mp hi)))

theorem area_increment {x y : ℕ → ℝ} {i : ℕ} {a : ℝ}
    (hxy : ∀ j < i, x j ≤ y j)
    (h : ∀ j < i, x j + y j ≤ a) :
    area y i - area x i ≤ a * (total y i - total x i) := by
  unfold area total
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum ?_
  intro j hj
  have hji := Finset.mem_range.mp hj
  nlinarith only [mul_le_mul_of_nonneg_right (h j hji) (sub_nonneg.mpr (hxy j hji))]

theorem prefix_norm_component {x : ℕ → ℝ} {i j : ℕ} {b : ℝ}
    (hj : j < i) (h : 0 ≤ x j) (hjb : x j ≤ b) :
    x j ≤ 3/4 * Real.sqrt (area x i + b^2) := by
  have hle : (x j)^2 ≤ area x i :=
    Finset.single_le_sum (f := fun l => (x l)^2) (fun _ _ => sq_nonneg _)
      (Finset.mem_range.mpr hj)
  have hs := Real.sq_sqrt (show 0 ≤ area x i + b^2 from
    add_nonneg (area_nonneg _ _) (sq_nonneg _))
  nlinarith [Real.sqrt_nonneg (area x i + b^2), pow_le_pow_left₀ h hjb 2]

theorem prefix_norm_increment {x y : ℕ → ℝ} {i : ℕ}
    (hx : ∀ j < i, 0 ≤ x j)
    (hxy : ∀ j < i, x j ≤ y j)
    (hb : 0 < y i) (hord : ∀ j < i, y j ≤ y i) :
    Real.sqrt (area y i + (y i)^2) - Real.sqrt (area x i + (y i)^2)
      ≤ 3/4 * (total y i - total x i) := by
  let T := Real.sqrt (area y i + (y i)^2)
  let U := Real.sqrt (area x i + (y i)^2)
  have hT : 0 < T := Real.sqrt_pos.mpr
    (add_pos_of_nonneg_of_pos (area_nonneg _ _) (sq_pos_of_pos hb))
  have hU : 0 ≤ U := Real.sqrt_nonneg _
  have hT2 : T^2 = area y i + (y i)^2 :=
    Real.sq_sqrt (add_nonneg (area_nonneg _ _) (sq_nonneg _))
  have hU2 : U^2 = area x i + (y i)^2 :=
    Real.sq_sqrt (add_nonneg (area_nonneg _ _) (sq_nonneg _))
  have hsum : ∀ j < i, x j + y j ≤ 3/4 * (T+U) := by
    intro j hj
    have h1 : x j ≤ 3/4 * U :=
      prefix_norm_component hj (hx j hj) ((hxy j hj).trans (hord j hj))
    have h2 : y j ≤ 3/4 * T :=
      prefix_norm_component hj ((hx j hj).trans (hxy j hj)) (hord j hj)
    linarith
  change T - U ≤ _
  apply le_of_mul_le_mul_left _ (add_pos_of_pos_of_nonneg hT hU)
  linarith only [hT2, hU2, area_increment hxy hsum]

/-- Each prefix passes the uncharged, single-cutoff bound. -/
def PrefixTest (r : ℝ) (y : ℕ → ℝ) (n : ℕ) : Prop :=
  ∀ i < n, total y (i+1) - area y (i+1) ≤ r * Real.sqrt (area y (i+1))

theorem ordered_dominates {r : ℝ} (hr : r ∈ parameters)
    {y : ℕ → ℝ} {n : ℕ}
    (hy : ∀ j < n, 0 < y j)
    (hord : ∀ i < n, ∀ j < i, y j ≤ y i)
    (htot : total y n < 1 / 4)
    (htest : PrefixTest r y n) :
    ∀ i < n, cellMass r i ≤ y i := by
  let x := cellMass r
  have hx : ∀ j, 0 ≤ x j :=
    fun j => (sub_nonneg.mpr hr.2).trans (cellMass_bounds hr j).1
  have hy0 : ∀ j < n, 0 ≤ y j := fun j hj => (hy j hj).le
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    have hxy : ∀ j < i, x j ≤ y j :=
      fun j hj => ih j hj (hj.trans hi)
    have hyt := total_mono hy0 (Nat.succ_le_of_lt hi)
    rw [total_succ] at hyt
    have hb : ∀ j < i, x j + y j ≤ 1/4 := by
      intro j hj
      have hsmall : y j ≤ total y i :=
        mass_le_total (fun k hk => hy0 k (hk.trans hi)) hj
      linarith only [hyt, htot, hxy j hj, hsmall, hord i hi j hj]
    have hsq := area_increment hxy hb
    have hnorm := prefix_norm_increment (fun j _ => hx j) hxy (hy i hi) (hord i hi)
    have hnon : 0 ≤ total y i - total x i :=
      sub_nonneg.mpr (Finset.sum_le_sum (fun j hj => hxy j (Finset.mem_range.mp hj)))
    have hmul := mul_le_mul_of_nonneg_left hnorm (show 0 ≤ r by linarith [hr.1])
    have hscale := mul_le_mul_of_nonneg_right hr.2
      (show 0 ≤ 3/4 * (total y i - total x i) by positivity)
    have htest' := htest i hi
    rw [total_succ, area_succ] at htest'
    apply step_le_of_balance hr (height_nonneg r i) (hy i hi)
      ((mass_le_total hy0 hi).trans (by linarith))
    rw [height_sq]
    have hxbal : total x i - area x i = r * height r i := prefix_balance hr i
    change y i * (1-y i) ≤ r * (Real.sqrt (area x i + (y i)^2) - height r i)
    linarith only [hscale, htest', hxbal, hsq, hmul]

end CommonExtrema
