import PeakFlat.Bridge.ColumnReduction
import Mathlib.Analysis.SpecificLimits.Basic

/-! The determinant cost of finitely many large columns is exponential.
Choosing the other column norms sufficiently small forces an integer
determinant to vanish. -/

noncomputable section
namespace PeakBridge
open Filter Topology Finset

theorem initial_column_bound {f : ℕ → ℝ} {q C : ℝ} (hq : 1 ≤ q) (hC : 0 ≤ C)
    (h : ∀ n, |f n| ≤ C*q^n) {n : ℕ} (j : Fin n) :
    (∑ i : Fin n, |f (i.val+j.val)|^2) ≤ (C*(2*q^2)^n)^2 := by
  have hpow : (n:ℝ) ≤ ((2:ℝ)^n)^2 := by
    rw [← pow_mul]
    exact le_trans (show (n:ℝ)≤2^n by exact_mod_cast (@Nat.lt_two_pow_self n).le)
      (pow_le_pow_right₀ (by norm_num) (by omega))
  calc
    _ ≤ ∑ _i : Fin n, (C*(q^2)^n)^2 := by
      refine sum_le_sum (fun i _ => pow_le_pow_left₀ (abs_nonneg _) ?_ _)
      rw [← pow_mul]
      exact (h _).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hq (by omega)) hC)
    _ = (n:ℝ) * (C*(q^2)^n)^2 := by simp
    _ ≤ ((2:ℝ)^n)^2 * (C*(q^2)^n)^2 :=
      mul_le_mul_of_nonneg_right hpow (sq_nonneg _)
    _ = _ := by rw [mul_pow 2]; ring

theorem two_column_bounds {d n : ℕ} (hd : d ≤ n)
    (M : Matrix (Fin n) (Fin n) ℝ) {A δ : ℝ} (ha : 0 ≤ A) (hδ : 0 ≤ δ)
    (hfirst : ∀ j : Fin n, j.val < d → (∑ i, |M i j|^2) ≤ A^2)
    (hlast : ∀ j : Fin n, d ≤ j.val → (∑ i, |M i j|^2) ≤ δ^2) :
    |M.det| ≤ A^d * δ^(n-d) := by
  let B (i : ℕ) := if i < d then A else δ
  have hb (j : Fin n) : 0 ≤ B j.val := by unfold B; split <;> assumption
  have hh (j : Fin n) : (∑ i, |M i j|^2) ≤ (B j.val)^2 := by
    unfold B
    split_ifs with hj
    · exact hfirst _ hj
    · exact hlast _ (le_of_not_gt hj)
  have he : (∏ i ∈ range n, B i) = A^d * δ^(n-d) := by
    have h1 : (∏ i ∈ range d,B i)=A^d := by
      have hEq : (∏ i ∈ range d,B i)=∏ _ ∈ range d,A := by
        exact prod_congr rfl (fun i hi => if_pos (mem_range.mp hi))
      simp only [hEq,prod_const,card_range]
    have h2 : (∏ i ∈ range (n-d), B (d+i)) = δ^(n-d) := by
      have hEq : (∏ i ∈ range (n-d), B (d+i))=∏ _ ∈ range (n-d),δ := by
        exact prod_congr rfl (fun i _ => if_neg (by omega))
      simp only [hEq,prod_const,card_range]
    have e := prod_range_add B d (n-d)
    rw [Nat.add_sub_of_le hd,h1,h2] at e
    exact e
  refine (hadamard_bound M (fun i => B i.val) hb hh).trans_eq ?_
  rw [Fin.prod_univ_eq_prod_range B,he]

theorem determinant_decay (d : ℕ) {R δ : ℝ} (hr : 0 < R) (hδ : 0 < δ)
    (h : R^d * δ < 1) (C : ℝ) :
    Tendsto (fun n : ℕ => (C*R^n)^d*δ^(n-d)) atTop (𝓝 0) := by
  rw [← tendsto_add_atTop_iff_nat d]
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : 0 ≤ R^d * δ) h).const_mul
    ((C*R^d)^d)
  rw [mul_zero] at ht
  refine ht.congr (fun n => ?_)
  rw [Nat.add_sub_cancel,pow_add,mul_pow (R^d),← pow_mul,Nat.mul_comm d n,pow_mul]
  rw [show C*(R^n*R^d)=(C*R^d)*R^n by ring,mul_pow (C*R^d),mul_assoc]

theorem small_residual_singular (a : ℕ → ℤ) {q C : ℝ} (hq : 1 ≤ q) (hC : 0 ≤ C)
    (ha : ∀ n, |(a n:ℝ)| ≤ C*q^n) {d : ℕ} (c : Fin d → ℝ)
    {δ : ℝ} (hδ : 0 < δ) (h : (2*q^2)^d*δ < 1)
    (hsmall : ∀ k n : ℕ, (∑ i : Fin n, |defect (fun i => (a i:ℝ)) c (i.val+k)|^2) ≤ δ^2) :
    ∀ᶠ n : ℕ in atTop, (hankel (fun i => (a i:ℝ)) n).det = 0 := by
  let f := fun i => (a i:ℝ)
  have ht := determinant_decay d (by positivity : 0 < 2*q^2) hδ h C
  filter_upwards [eventually_ge_atTop d,ht.eventually (gt_mem_nhds zero_lt_one)] with n hn hn'
  apply integer_hankel_zero
  rw [← reduced_det _ c]
  refine lt_of_le_of_lt (two_column_bounds hn _ (by positivity) hδ.le ?_ ?_) hn'
  · intro j hj
    simp only [reduced_short _ c _ j hj]
    exact initial_column_bound hq hC ha j
  · intro j hj
    simp only [reduced_long _ c _ j hj]
    exact hsmall _ _

end PeakBridge
