import Mathlib.Analysis.MeanInequalities

/-! Finite neighbor sums with bounded row and column degrees. -/
namespace SmoothDissonance.Neighbors

variable {ι : Type*} [DecidableEq ι]

/-- Dividing row sums by the common degree bound gives a contraction in q-energy.
Neither the finite index set nor any of its rows needs to be nonempty. -/
theorem neighborAverage_contraction (I : Finset ι) (N : ι → Finset ι) (m : ι → ℝ)
    {D : ℕ} (hD : 1 ≤ D) {q : ℝ} (hq : 1 ≤ q)
    (hm : ∀ j ∈ I, 0 ≤ m j) (hsub : ∀ i ∈ I, N i ⊆ I)
    (hrow : ∀ i ∈ I, (N i).card ≤ D)
    (hcol : ∀ j ∈ I, (I.filter fun i => j ∈ N i).card ≤ D) :
    (∑ i ∈ I, ((∑ j ∈ N i, m j) / (D : ℝ)) ^ q) ≤ ∑ j ∈ I, m j ^ q := by
  have hd : 0 < (D : ℝ) := by exact_mod_cast (show 0 < D from hD)
  have hmass (i) (hi : i ∈ I) : 0 ≤ ∑ j ∈ N i, m j :=
    Finset.sum_nonneg fun j hj => hm j (hsub i hi hj)
  have row (i) (hi : i ∈ I) :
      ((∑ j ∈ N i, m j) / (D : ℝ)) ^ q ≤ (∑ j ∈ N i, m j ^ q) / D := by
    have hr := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (N i) hq
      (fun j hj => hm j (hsub i hi hj))
    have hr' : (∑ j ∈ N i, m j) ^ q ≤ (D : ℝ) ^ (q - 1) * ∑ j ∈ N i, m j ^ q :=
      hr.trans (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hrow i hi) (sub_nonneg.mpr hq))
        (Finset.sum_nonneg fun j hj => Real.rpow_nonneg (hm j (hsub i hi hj)) q))
    rw [Real.div_rpow (hmass i hi) hd.le, div_le_div_iff₀ (Real.rpow_pos_of_pos hd _) hd]
    calc
      _ ≤ ((D : ℝ) ^ (q - 1) * ∑ j ∈ N i, m j ^ q) * D :=
        mul_le_mul_of_nonneg_right hr' hd.le
      _ = _ := by rw [Real.rpow_sub_one hd.ne']; field_simp
  have total :
      (∑ i ∈ I, ∑ j ∈ N i, m j ^ q) ≤ (D : ℝ) * ∑ j ∈ I, m j ^ q := by
    calc
      _ = ∑ i ∈ I, ∑ j ∈ I, if j ∈ N i then m j ^ q else 0 := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [← Finset.sum_filter]
        have h : I.filter (fun j => j ∈ N i) = N i := by
          ext j
          exact Finset.mem_filter.trans ⟨And.right, fun hj => ⟨hsub i hi hj, hj⟩⟩
        rw [h]
      _ = ∑ j ∈ I, ∑ i ∈ I, if j ∈ N i then m j ^ q else 0 := Finset.sum_comm
      _ ≤ _ := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j hj => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcol j hj)
          (Real.rpow_nonneg (hm j hj) _)
  calc
    _ ≤ ∑ i ∈ I, (∑ j ∈ N i, m j ^ q) / (D : ℝ) := Finset.sum_le_sum row
    _ = (∑ i ∈ I, ∑ j ∈ N i, m j ^ q) / (D : ℝ) := (Finset.sum_div _ _ _).symm
    _ ≤ _ := (div_le_iff₀ hd).2 (by simpa only [mul_comm (D : ℝ)] using total)

/-- The bilinear neighbor estimate with its degree loss to the exact power q−1. -/
theorem neighborMass_bound (I : Finset ι) (N : ι → Finset ι) (m : ι → ℝ)
    {D : ℕ} (hD : 1 ≤ D) {q : ℝ} (hq : 1 < q)
    (hm : ∀ j ∈ I, 0 ≤ m j) (hsub : ∀ i ∈ I, N i ⊆ I)
    (hrow : ∀ i ∈ I, (N i).card ≤ D)
    (hcol : ∀ j ∈ I, (I.filter fun i => j ∈ N i).card ≤ D) :
    (∑ i ∈ I, m i * (∑ j ∈ N i, m j) ^ (q - 1)) ≤
      (D : ℝ) ^ (q - 1) * ∑ i ∈ I, m i ^ q := by
  let a (i : ι) : ℝ := (∑ j ∈ N i, m j) / D
  have hd : 0 < (D : ℝ) := by exact_mod_cast (show 0 < D from hD)
  have ha (i) (hi : i ∈ I) : 0 ≤ a i :=
    div_nonneg (Finset.sum_nonneg fun j hj => hm j (hsub i hi hj)) hd.le
  have hcontract : (∑ i ∈ I, a i ^ q) ≤ ∑ i ∈ I, m i ^ q :=
    neighborAverage_contraction I N m hD hq.le hm hsub hrow hcol
  let p := Real.conjExponent q
  have hp : q.HolderConjugate p := Real.HolderConjugate.conjExponent hq
  have hdual : (∑ i ∈ I, m i * a i ^ (q - 1)) ≤ ∑ i ∈ I, m i ^ q := by
    calc
      _ ≤ ∑ i ∈ I, (m i ^ q / q + a i ^ q / p) := by
        refine Finset.sum_le_sum fun i hi => ?_
        simpa only [← Real.rpow_mul (ha i hi), hp.sub_one_mul_conj] using
          Real.young_inequality_of_nonneg (hm i hi) (Real.rpow_nonneg (ha i hi) (q - 1)) hp
      _ = (∑ i ∈ I, m i ^ q) / q + (∑ i ∈ I, a i ^ q) / p := by
        rw [Finset.sum_add_distrib, Finset.sum_div, Finset.sum_div]
      _ ≤ (∑ i ∈ I, m i ^ q) / q + (∑ i ∈ I, m i ^ q) / p :=
        add_le_add_right (div_le_div_of_nonneg_right hcontract hp.symm.nonneg) _
      _ = _ := by rw [div_eq_mul_inv, div_eq_mul_inv, ← mul_add, hp.inv_add_inv_eq_one, mul_one]
  calc
    _ = (D : ℝ) ^ (q - 1) * ∑ i ∈ I, m i * a i ^ (q - 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hs : (D : ℝ) * a i = ∑ j ∈ N i, m j := by dsimp [a]; field_simp
      rw [← hs, Real.mul_rpow hd.le (ha i hi)]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hdual (Real.rpow_nonneg hd.le _)

end SmoothDissonance.Neighbors
