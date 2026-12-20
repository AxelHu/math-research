import AtomicProfiles.Recurrence
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-! Translate a product of finite differences into a polynomial in the
initial unit complex coordinate, cancelling one common power of X. -/

noncomputable section
namespace AtomicProfiles
open Polynomial

def annihilator (b : ℕ) : {m : ℕ} → (Fin m → ℂ) → ℕ → ℂ[X]
  | 0, _, t => X^(b^t-1)
  | m+1, w, t =>
      annihilator b (fun i : Fin m => w i.succ) (t+1) -
        C (w 0) * annihilator b (fun i : Fin m => w i.succ) t

variable {b m : ℕ}

lemma eval_annihilator (hb : 2 ≤ b) (w : Fin m → ℂ) (z : ℂ) (t : ℕ) :
    z * (annihilator b w t).eval z =
      eliminate w (fun n => z^(b^n)) t := by
  induction m generalizing t with
  | zero =>
    rw [annihilator, eliminate, eval_pow, eval_X, ← pow_succ',
      Nat.sub_add_cancel (one_le_pow₀ (show 1 ≤ b by omega))]
  | succ m ih =>
    rw [annihilator, eliminate, eval_sub, eval_mul, eval_C, mul_sub, ih,
      mul_left_comm z (w 0), ih]

lemma annihilator_zero_later (hb : 2 ≤ b) (w : Fin m → ℂ) (t : ℕ) :
    (annihilator b w (t+1)).eval 0 = 0 := by
  induction m generalizing t with
  | zero =>
    have hpow : 1 < b^(t+1) := one_lt_pow₀ hb (by omega)
    rw [annihilator, eval_pow, eval_X, zero_pow (by omega)]
  | succ m ih =>
    rw [annihilator, eval_sub, eval_mul, ih, ih, mul_zero, sub_zero]

lemma annihilator_origin (hb : 2 ≤ b) (w : Fin m → ℂ) (hw : ∀ i, w i ≠ 0) :
    (annihilator b w 0).eval 0 ≠ 0 := by
  induction m with
  | zero => simp [annihilator]
  | succ m ih =>
    rw [annihilator, eval_sub, eval_mul, eval_C, annihilator_zero_later hb,
      zero_sub, neg_ne_zero]
    exact mul_ne_zero (hw 0) (ih _ (fun i => hw i.succ))

lemma annihilator_degree (hb : 2 ≤ b) (w : Fin m → ℂ) (t : ℕ) :
    (annihilator b w t).natDegree = b^(t+m)-1 := by
  induction m generalizing t with
  | zero => simp [annihilator]
  | succ m ih =>
    have ht : b^(t+m) < b^(t+1+m) :=
      pow_lt_pow_right₀ hb (by omega)
    have h₁ : 0 < b^(t+m) := by positivity
    rw [annihilator, natDegree_sub_eq_left_of_natDegree_lt, ih,
      show t+1+m=t+(m+1) by omega]
    apply (natDegree_C_mul_le _ _).trans_lt
    rw [ih, ih]
    omega

end AtomicProfiles
