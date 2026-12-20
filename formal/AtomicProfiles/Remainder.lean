import AtomicProfiles.Annihilator

/-! The leading power and the lower-degree remainder are separated
by a gap in their possible degrees. -/

noncomputable section
namespace AtomicProfiles
open Polynomial

variable {m b : ℕ}

def lowerTerms (b : ℕ) (w : Fin m → ℂ) :=
  (X : ℂ[X])^(b^m-1) - annihilator b w 0

private lemma decompose (a d f : ℂ[X]) : a - (d - f) = a - d + f := by ring

lemma tail_degree (hb : 2 ≤ b) (w : Fin (m+1) → ℂ) (t : ℕ) :
    ((X:ℂ[X])^(b^(t+(m+1))-1) - annihilator b w t).natDegree ≤ b^(t+m)-1 := by
  induction m generalizing t with
  | zero =>
    rw [annihilator, annihilator, annihilator, sub_sub_cancel]
    apply (natDegree_C_mul_le _ _).trans
    simp
  | succ m ih =>
    rw [annihilator, decompose]
    apply (natDegree_add_le _ _).trans
    apply max_le
    · rw [show t+(m+1+1) = t+1+(m+1) by omega,
        show t+m.succ = t+1+m by omega]
      exact ih _ (t+1)
    · apply (natDegree_C_mul_le _ _).trans
      rw [annihilator_degree hb]

theorem lower_degree (hb : 2 ≤ b) (hm : 0 < m) (w : Fin m → ℂ) :
    (lowerTerms b w).natDegree ≤ b^(m-1)-1 := by
  cases m with
  | zero => omega
  | succ m => simpa only [lowerTerms,Nat.zero_add,Nat.succ_sub_one] using tail_degree hb w 0

lemma lower_origin (hb : 2 ≤ b) (hm : 0 < m)
    (w : Fin m → ℂ) (hw : ∀ i, w i ≠ 0) :
    (lowerTerms b w).coeff 0 ≠ 0 := by
  have he : 1 < b^m := one_lt_pow₀ hb hm.ne'
  rw [coeff_zero_eq_eval_zero,lowerTerms,eval_sub,eval_pow,eval_X,zero_pow (by omega),
    zero_sub,neg_ne_zero]
  exact annihilator_origin hb w hw

lemma lower_on_root {z : ℂ} (w : Fin m → ℂ) (hz : (annihilator b w 0).eval z = 0) :
    (lowerTerms b w).eval z = z^(b^m-1) := by
  rw [lowerTerms,eval_sub,hz,sub_zero,eval_pow,eval_X]

end AtomicProfiles
