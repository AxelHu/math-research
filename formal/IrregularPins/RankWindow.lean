import IrregularPins.Uniform
import PairedEntropy.Rare

/-! Sliding-window KL, including the two truncated ends. All lengths use the same tilt. -/

noncomputable section
open Finset SpreadProjections PinnedProfiles PairedEntropy Real
open scoped Classical

namespace IrregularPins.Persist


theorem remove_ends (f : ℕ → ℝ) (J h : ℕ) :
    (∑ j ∈ range J, (f (h+j) - f j)) = ∑ j ∈ range h, (f (J+j) - f j) := by
  rw [sum_sub_distrib, sum_sub_distrib]
  have e := sum_range_add f h J
  rw [Nat.add_comm h J, sum_range_add f J h] at e
  linarith only [e]

theorem window (f : ℕ → ℝ) (J h : ℕ) {K : ℝ}
    (hf : ∀ j, 0 ≤ f j) (hk : ∀ j, f j ≤ K) :
    (∑ j ∈ range J, (f (h+j) - f j)) ≤ h*K := by
  rw [remove_ends]
  exact (sum_le_sum (fun j _ => (sub_le_self _ (hf j)).trans (hk (J+j)))).trans_eq
    (by rw [sum_const,card_range,nsmul_eq_mul])

variable {Ω I : Type*} [Fintype Ω] [Fintype I] {J : ℕ} (Q P : Law Ω)
  (f : ℕ → Ω → I)

def short (h : ℕ) (p : ℝ) (j : ℕ) (x : Ω) :=
  P.massAt (f (h+j)) x < p * P.massAt (f j) x

def Branch (J h : ℕ) (D : ℝ) :=
  ∀ j < J, ∀ a, ((reached (f (h+j)) (fun x => f j x = a)).card:ℝ) ≤ D

theorem rare_window (hac : Q.Dominated P) {h : ℕ} {D p : ℝ}
    (hn : Nested f (J+h)) (hf : Branch f J h D) (hp : 0 ≤ p) :
    log 2 * Q.tally J (short P f h p) ≤ h*Q.kl P + J*(D*p) := by
  have he (j) (hj : j ∈ range J) :
      log 2 * Q.mass (short P f h p j) ≤
        (Q.cost P (f (h+j)) - Q.cost P (f j)) + D*p := by
    have hj' := mem_range.mp hj
    let g (k : ℕ) := if k = 0 then f j else f (h+j)
    have hf' : Fanout g 1 D := by
      intro i hi a
      have e : i = 0 := by omega
      subst i
      exact hf j hj' a
    have hr : Refines (f j) (f (h+j)) := hn _ _ (by omega) (by omega)
    have ho : Known (f (h+j)) (short P f h p j) := by
      intro x y hxy
      unfold short Law.massAt
      rw [hxy,hr x y hxy]
    have ht := exp_child Q P hac (f j) (f (h+j)) _ ho
      (log_nonneg (by norm_num : (1:ℝ) ≤ 2))
      (light_posterior P g hf' hp (i:=0) zero_lt_one)
    rw [Q.chain_rule P hac hr,exp_log (by norm_num : (0:ℝ) < 2)] at ht
    linarith only [ht]
  have h₁ := sum_le_sum he
  rw [← mul_sum,sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at h₁
  exact h₁.trans (add_le_add (window (fun i => Q.cost P (f i)) J h
    (fun i => Q.cost_nonneg P hac _) (fun i => Q.cost_le P hac _)) le_rfl)

end IrregularPins.Persist
