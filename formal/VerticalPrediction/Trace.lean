import VerticalPrediction.Gram

/-!
# Testing an entrywise square using the rank of the original matrix

For a matrix whose rows and columns have squared norm at most D, the
pairing of the squared moduli against a test of norm b is bounded by
b times D times the rank. The proof does not form a squared-rank bound.
-/

namespace VerticalPrediction

open Matrix ComplexConjugate
noncomputable section

variable {R S : Type*} [Fintype R] [Fintype S]

def pair {ι : Type*} (U : ι → S → ℂ) (i j : S) (r : ι) := U r i * conj (U r j)

omit [Fintype S] in
lemma flip_energy {ι : Type*} [Fintype ι] (U : ι → S → ℂ) (i j : S) :
    energy (pair U j i) = energy (pair U i j) := by
  refine Finset.sum_congr rfl fun r _ => ?_
  simp [pair, mul_comm]

omit [Fintype S] in
lemma pair_bound (I : Finset S) (w : S → ℝ) (U : R → S → ℂ) (D : ℝ)
    (hunit : ∀ i ∈ I, energy (fun r => U r i) = 1)
    (hrow : ∀ r, (∑ i ∈ I, (w i * ‖U r i‖)^2) ≤ D) :
    (∑ i ∈ I, ∑ j ∈ I, w i * w j * energy (pair U i j)) ≤ D * I.card := by
  calc
    _ = ∑ r, (∑ i ∈ I, w i * ‖U r i‖ ^ 2) ^ 2 := by
      simp only [energy, pair, norm_mul, RCLike.norm_conj, mul_pow, Finset.mul_sum]
      rw [Finset.sum_comm]
      conv_rhs => simp only [sq, Finset.sum_mul, Finset.mul_sum]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i _ => ?_
      ring
    _ ≤ ∑ r, D * ∑ i ∈ I, ‖U r i‖ ^ 2 := by
      refine Finset.sum_le_sum fun r _ => ?_
      have hc := Finset.sum_mul_sq_le_sq_mul_sq I
        (fun i => w i * ‖U r i‖) (fun i => ‖U r i‖)
      simp only [mul_assoc, ← sq] at hc
      exact hc.trans (mul_le_mul_of_nonneg_right (hrow r)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      have hh : ∑ i ∈ I, ∑ r, ‖U r i‖ ^ 2 = (I.card : ℝ) := by
        calc
          _ = ∑ _i ∈ I, (1 : ℝ) := Finset.sum_congr rfl fun i hi => hunit i hi
          _ = _ := by simp
      rw [hh]

def correlation (A V : Matrix R S ℂ) := ∑ r, ∑ s, A r s * (‖V r s‖ ^ 2 : ℝ)

lemma expand_correlation {V : Matrix R S ℂ} (d : Factors V) (A : Matrix R S ℂ) :
    correlation A V =
    ∑ i ∈ d.active, ∑ j ∈ d.active, ((d.weight i * d.weight j : ℝ) : ℂ) *
      test A (pair d.left i j) (pair d.right j i) := by
  let t (r : R) (s : S) (i j : S) := ((d.weight i * d.weight j : ℝ) : ℂ) *
    (A r s * pair d.left i j r * pair d.right j i s)
  calc
    _ = ∑ r, ∑ s, ∑ i ∈ d.active, ∑ j ∈ d.active, t r s i j := by
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, d.expansion]
      simp only [map_sum, map_mul, Finset.sum_mul, Finset.mul_sum, Complex.conj_ofReal,
        starRingEnd_self_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp only [t, pair, Complex.ofReal_mul]
      ring
    _ = _ := by
      simp only [test, Finset.mul_sum]
      conv_lhs =>
        arg 2
        ext r
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      conv_lhs =>
        arg 2
        ext r
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]

theorem correlation_bound {A : Matrix R S ℂ} {b D : ℝ} (hb : 0 ≤ b) (ha : passes A b)
    (V : Matrix R S ℂ) (hr : ∀ r, energy (V r) ≤ D)
    (hc : ∀ s, energy (fun r => V r s) ≤ D) :
    ‖correlation A V‖ ≤ b * D * V.rank := by
  let d := factors V
  have hl := pair_bound d.active d.weight d.left D d.left_unit
    (fun r => (d.rows r).trans_le (hr r))
  have hu := pair_bound d.active d.weight d.right D d.right_unit
    (fun s => (d.cols s).trans_le (hc s))
  let z (i j : S) := ((d.weight i * d.weight j : ℝ) : ℂ) *
    test A (pair d.left i j) (pair d.right j i)
  have hsum : correlation A V = ∑ i ∈ d.active, ∑ j ∈ d.active, z i j :=
    expand_correlation d A
  have step (i j : S) : 2 * ‖z i j‖ ≤ b *
      (d.weight i * d.weight j * energy (pair d.left i j) +
       d.weight i * d.weight j * energy (pair d.right i j)) := by
    have hw := mul_nonneg (d.nonneg i) (d.nonneg j)
    have ht := mul_le_mul_of_nonneg_left (ha (pair d.left i j) (pair d.right j i)) hw
    rw [flip_energy d.right i j] at ht
    dsimp [z]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw]
    linarith
  have htri : ‖correlation A V‖ ≤ ∑ i ∈ d.active, ∑ j ∈ d.active, ‖z i j‖ := by
    rw [hsum]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
  have htot := Finset.sum_le_sum (s := d.active) fun i _ =>
    Finset.sum_le_sum (s := d.active) fun j _ => step i j
  simp only [← Finset.mul_sum, Finset.sum_add_distrib] at htot
  rw [d.size] at hl hu
  linarith [mul_le_mul_of_nonneg_left (add_le_add hl hu) hb]

end
end VerticalPrediction
