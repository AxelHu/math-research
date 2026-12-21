import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.MeanInequalitiesPow

/-! Finite weighted real power means and an overlap estimate for nonnegative matrices. -/
namespace SmoothDissonance.PowerMean
open Finset
open scoped BigOperators

variable {ι κ : Type*}

/-- Homogeneous Jensen inequality on a finite set; no positive-mass assumption. -/
theorem weighted_rpow (s : Finset ι) {q : ℝ} (hq : 1 < q) (w v : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hv : ∀ i ∈ s, 0 ≤ v i) :
    (∑ i ∈ s, w i * v i) ^ q ≤
      (∑ i ∈ s, w i) ^ (q - 1) * ∑ i ∈ s, w i * v i ^ q := by
  let M := ∑ i ∈ s, w i
  have hM : 0 ≤ M := Finset.sum_nonneg hw
  have hq0 : 0 < q := lt_trans zero_lt_one hq
  rcases hM.eq_or_lt with hzero | hpos
  · have h0 : (∑ i ∈ s, w i) = 0 := hzero.symm
    have hw0 := (Finset.sum_eq_zero_iff_of_nonneg hw).mp h0
    have hsum : (∑ i ∈ s, w i * v i) = 0 :=
      Finset.sum_eq_zero (fun i hi => by rw [hw0 i hi, zero_mul])
    rw [hsum, h0, Real.zero_rpow hq0.ne', Real.zero_rpow (sub_pos.mpr hq).ne', zero_mul]
  · have norm_one : ∑ i ∈ s, w i / M = 1 := by
      rw [← Finset.sum_div, show ∑ i ∈ s, w i = M from rfl, div_self hpos.ne']
    have normalized := Real.rpow_arith_mean_le_arith_mean_rpow s (fun i => w i / M) v
      (fun i hi => div_nonneg (hw i hi) hM) norm_one hv hq.le
    have scale (b : ι → ℝ) :
        (∑ i ∈ s, w i / M * b i) = (∑ i ∈ s, w i * b i) / M := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    rw [scale, scale, Real.div_rpow (Finset.sum_nonneg (fun i hi => mul_nonneg (hw i hi) (hv i hi))) hM] at normalized
    have cleared := (div_le_iff₀ (Real.rpow_pos_of_pos hpos q)).mp normalized
    calc
      _ ≤ _ := cleared
      _ = M ^ (q - 1) * ∑ i ∈ s, w i * v i ^ q := by
        rw [Real.rpow_sub_one hpos.ne']
        ring

/-- The mass may be taken on any subset covering every positive input. -/
theorem weighted_rpow_on_cover (I S : Finset ι) {q : ℝ} (hq : 1 < q) (w v : ι → ℝ)
    (hw : ∀ i ∈ I, 0 ≤ w i) (hv : ∀ i ∈ I, 0 ≤ v i)
    (hsub : S ⊆ I) (hcover : ∀ i ∈ I, 0 < v i → i ∈ S) :
    (∑ i ∈ I, w i * v i) ^ q ≤
      (∑ i ∈ S, w i) ^ (q - 1) * ∑ i ∈ I, w i * v i ^ q := by
  have hoff (i : ι) (hi : i ∈ I) (h : i ∉ S) : v i = 0 :=
    le_antisymm (le_of_not_gt (fun hpos => h (hcover i hi hpos))) (hv i hi)
  have hsum : (∑ i ∈ S, w i * v i) = ∑ i ∈ I, w i * v i :=
    Finset.sum_subset hsub (fun i hi h => by rw [hoff i hi h, mul_zero])
  have hpowsum : (∑ i ∈ S, w i * v i ^ q) = ∑ i ∈ I, w i * v i ^ q :=
    Finset.sum_subset hsub (fun i hi h => by
      rw [hoff i hi h, Real.zero_rpow (lt_trans zero_lt_one hq).ne', mul_zero])
  rw [← hsum, ← hpowsum]
  exact weighted_rpow S hq w v (fun i hi => hw i (hsub hi)) (fun i hi => hv i (hsub hi))

/-- In particular, only the weights at strictly positive values are needed. -/
theorem weighted_rpow_on_support (I : Finset ι) {q : ℝ} (hq : 1 < q) (w v : ι → ℝ)
    (hw : ∀ i ∈ I, 0 ≤ w i) (hv : ∀ i ∈ I, 0 ≤ v i) :
    (∑ i ∈ I, w i * v i) ^ q ≤
      (∑ i ∈ I.filter (fun i => 0 < v i), w i) ^ (q - 1) * ∑ i ∈ I, w i * v i ^ q := by
  exact weighted_rpow_on_cover I _ hq w v hw hv (Finset.filter_subset _ _)
    (fun i hi h => Finset.mem_filter.mpr ⟨hi, h⟩)

/-- Finite superadditivity of the q-th power for nonnegative summands. -/
theorem sum_rpow_le_rpow_sum (J : Finset κ) {q : ℝ} (hq : 1 < q) (f : κ → ℝ)
    (hf : ∀ j ∈ J, 0 ≤ f j) :
    ∑ j ∈ J, f j ^ q ≤ (∑ j ∈ J, f j) ^ q := by
  classical
  induction J using Finset.induction_on with
  | empty => simp [Real.zero_rpow (lt_trans zero_lt_one hq).ne']
  | @insert b J hb ih =>
    have hf' : ∀ j ∈ J, 0 ≤ f j := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hb, Finset.sum_insert hb]
    exact (add_le_add (le_refl (f b ^ q)) (ih hf')).trans
      (Real.add_rpow_le_rpow_add (hf b (Finset.mem_insert_self _ _)) (Finset.sum_nonneg hf') hq.le)

/-- Column sparsity gives the overlap factor; the row masses need not be normalized. -/
theorem sparse_matrix_rpow (I : Finset ι) (J : Finset κ) {q : ℝ} (hq : 1 < q)
    (N : ℕ) (a : ι → κ → ℝ) (ha : ∀ i ∈ I, ∀ j ∈ J, 0 ≤ a i j)
    (hn : ∀ j ∈ J, (I.filter (fun i => a i j ≠ 0)).card ≤ N) :
    (∑ j ∈ J, (∑ i ∈ I, a i j) ^ q) ≤
      (N : ℝ) ^ (q - 1) * ∑ i ∈ I, (∑ j ∈ J, a i j) ^ q := by
  classical
  have hcol (j : κ) (hj : j ∈ J) : (∑ i ∈ I, a i j) ^ q ≤
      (N : ℝ) ^ (q - 1) * ∑ i ∈ I, a i j ^ q := by
    let S := I.filter (fun i => a i j ≠ 0)
    have hSc : (S.card : ℝ) ≤ N := by exact_mod_cast hn j hj
    have h := weighted_rpow_on_cover I S hq (fun _ => 1) (fun i => a i j)
      (fun _ _ => zero_le_one) (fun i hi => ha i hi j hj) (Finset.filter_subset _ _)
      (fun i hi hp => Finset.mem_filter.mpr ⟨hi, hp.ne'⟩)
    simp only [one_mul, Finset.sum_const, nsmul_eq_mul, mul_one] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (Nat.cast_nonneg _) hSc (sub_nonneg.mpr hq.le))
      (Finset.sum_nonneg (fun i hi => Real.rpow_nonneg (ha i hi j hj) _)))
  calc
    _ ≤ ∑ j ∈ J, (N : ℝ) ^ (q - 1) * ∑ i ∈ I, a i j ^ q := Finset.sum_le_sum hcol
    _ = (N : ℝ) ^ (q - 1) * ∑ i ∈ I, ∑ j ∈ J, a i j ^ q := by
      rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (fun i hi => sum_rpow_le_rpow_sum J hq (a i) (ha i hi)))
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)

end SmoothDissonance.PowerMean
