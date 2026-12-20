import DependentRotations.WeakProject

/-!
# The weak fourth variation scale
-/

noncomputable section
namespace DependentRotations
open Finset

variable {E : Type*} [NormedAddCommGroup E] {N : ℕ} {x : ℕ → E} {B : ℝ}

def FourthLE (N : ℕ) (x : ℕ → E) (B : ℝ) : Prop := DyadicLE N x (Real.sqrt 2) B

lemma fourth_gap : ((6:ℝ)+1)^2 ≤ (6:ℝ)^2 * Real.sqrt 2 := by
  have h : (7/5 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  linarith

lemma fourth_scale : 1 ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)

lemma fourth_pad (hN : 0 < N) : Real.sqrt 2 ^ Nat.clog 2 N ≤ 2*Real.sqrt N := by
  have hb : 2^Nat.clog 2 N ≤ 2*N := by
    rcases (show 1 ≤ N from hN).eq_or_lt with h|h
    · subst N; simp
    have hh := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) h
    have hg := Nat.clog_pos (by decide : 1 < 2) h
    calc
      _ = 2*2^(Nat.clog 2 N).pred := by
        rw [← pow_succ']
        exact congrArg (fun j : ℕ => (2 : ℕ)^j) (Nat.succ_pred_eq_of_pos hg).symm
      _ ≤ _ := Nat.mul_le_mul_left 2 hh.le
  have hv : (Real.sqrt 2 ^ Nat.clog 2 N)^2 ≤ (2*Real.sqrt N)^2 := by
    rw [← pow_mul, mul_comm (Nat.clog 2 N) 2,pow_mul,Real.sq_sqrt (by norm_num),
        mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
    have h : (2:ℝ)^Nat.clog 2 N ≤ 2*N := by exact_mod_cast hb
    linarith only [h,show (0:ℝ) ≤ N by positivity]
  exact le_of_sq_le_sq hv (by positivity)

lemma FourthLE.adjacent (h : FourthLE N x B) (hN : 0 < N) :
    ∑ i ∈ range N, ‖x (i+1) - x i‖^2 ≤ (2*Real.sqrt N) * B := by
  let u := fun i : ℕ => min i N
  have hm : Monotone u := monotone_id.min monotone_const
  have he : energy x N = energy (x ∘ u) N := by
    apply energy_agree
    intro i hi
    simp [u, min_eq_left hi]
  have ht : energy (x ∘ u) (2 ^ Nat.clog 2 N) ≤ Real.sqrt 2 ^ Nat.clog 2 N * B :=
    h _ u (by simp [u]) hm (min_le_right _ _)
  refine le_trans (b := energy x N) (le_add_of_nonneg_left (sq_nonneg _)) ?_
  rw [he]
  exact (energy_mono _ (Nat.le_pow_clog (by decide : 1 < 2) N)).trans
    (ht.trans (mul_le_mul_of_nonneg_right (fourth_pad hN) (DyadicLE.nonneg h)))

variable {𝕜 : Type*} [RCLike 𝕜] [InnerProductSpace 𝕜 E] {P Q : ℕ → E →L[𝕜] E}

theorem Chain.fourth (hp : Chain N P) (hx : FourthLE N x B) :
    FourthLE N (fun i => P i (x i)) (8^2*B) := by
  simpa only [show (6:ℝ)+2 = 8 by norm_num] using hp.dyadic_power hx
    (by norm_num : (0:ℝ) < 6) fourth_scale fourth_gap

theorem Chain.fourth_alternating (hp : Chain N P) (hq : Chain N Q) (hx : FourthLE N x B)
    (k : ℕ) : FourthLE N (fun i => ((P i * Q i)^k) (x i)) (8^(4*k)*B) := by
  simpa only [show (6:ℝ)+2 = 8 by norm_num] using hp.dyadic_alternating hq hx
    (by norm_num : (0:ℝ) < 6) fourth_scale fourth_gap k

end DependentRotations
