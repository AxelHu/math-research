import CircleLists.Ordered.Young

/-! A local list majorant implies a sharp operator-order compression after the simultaneous inverse. -/

noncomputable section
open Finset Matrix
open scoped Classical ComplexConjugate ComplexOrder MatrixOrder

namespace CircleLists.Ordered

variable {Z W : Type*} [Fintype Z] [Fintype W] [DecidableEq Z]

omit [DecidableEq Z] in
theorem gram_mul (K : Matrix Z Z ℂ) (T : Matrix Z W ℂ) :
    gram (K*T) = K * gram T * Kᴴ := by
  rw [gram,gram,conjTranspose_mul,Matrix.mul_assoc K T,Matrix.mul_assoc K,Matrix.mul_assoc T]

theorem compressed_le {T : Matrix Z W ℂ} {B : Matrix Z Z ℂ} (hB : B.PosSemidef)
    {c : ℝ} (h : gram T ≤ c • (1+B)) :
    gram (resolvent B * T) ≤ c • resolvent B := by
  rw [gram_mul]
  apply (congruence h (resolvent B)).trans
  erw [Matrix.mul_smul,Matrix.smul_mul,Resolvent.left hB,Matrix.one_mul,Resolvent.adjoint hB]
  exact le_rfl

variable {I : Type*} [Fintype I]
variable {F : I → Matrix Z Z ℂ} {S : I → Finset Z} {M r a : ℝ}

omit [Fintype W] in
theorem local_sum_le (h : ∀ i, (F i).IsHermitian) (hs : ∀ i, Supported (S i) (F i))
    (hk : ∀ z, (hits S z : ℝ) ≤ a^2) (ha : 0 < a) (hr : 0 < r) (hM : 0 ≤ M) :
    M • (1 : Matrix Z Z ℂ) + ∑ i, F i ≤
      (M+r*(a/2)) • (1+squares (normal r F)) := by
  have hn := normal_hermitian h r
  have hv : (1 : Matrix Z Z ℂ) ≤ 1+squares (normal r F) :=
    le_add_of_nonneg_right (squares_psd hn).nonneg
  have hh := order_scale (linear_sum hn (Supported.normal hs r) hk ha) hr.le
  rw [normal_sum hr.ne'] at hh
  apply (add_le_add (order_scale hv hM) hh).trans
  erw [smul_smul,add_smul]
  exact le_rfl

theorem small_damp {T : Matrix Z W ℂ} (h : ∀ i, (F i).IsHermitian)
    (hs : ∀ i, Supported (S i) (F i)) (hk : ∀ z, (hits S z:ℝ) ≤ a^2)
    (ha : 0 < a) (hr : 0 < r) (hM : 0 ≤ M)
    (hT : gram T ≤ M • (1 : Matrix Z Z ℂ) + ∑ i, F i) :
    gram (damp r F * T) ≤ (M+r*(a/2)) • damp r F :=
  compressed_le (squares_psd (normal_hermitian h r))
    (hT.trans (local_sum_le h hs hk ha hr hM))

theorem small_damp_one {T : Matrix Z W ℂ} (h : ∀ i, (F i).IsHermitian)
    (hs : ∀ i, Supported (S i) (F i)) (hk : ∀ z, (hits S z:ℝ) ≤ a^2)
    (ha : 0 < a) (hr : 0 < r) (hM : 0 ≤ M)
    (hT : gram T ≤ M • (1 : Matrix Z Z ℂ) + ∑ i, F i) :
    gram (damp r F * T) ≤ (M+r*(a/2)) • (1 : Matrix Z Z ℂ) :=
  (small_damp h hs hk ha hr hM hT).trans
    (order_scale (damp_le_one h r) (by positivity))

end CircleLists.Ordered
