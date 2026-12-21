import IrregularPins.Diagonal

/-! Explicit finite margins and absorption of the number of possible zoom depths. -/

noncomputable section
open Finset SpreadProjections PinnedProfiles PairedEntropy Real
open scoped Classical

namespace IrregularPins


open Filter

variable {d s t q ζ β η r N C D K : ℝ}

theorem small_errors (P : Surface d s t q) (hg : 25*η < surplus d q ζ β)
    (hr : 0 ≤ r) (hr' : r ≤ η) (hn : 0 < N) (hf : q*log 2 ≤ η*N)
    (hk : K ≤ η*N) (hc : C ≤ η*N) (hd : D ≤ η*N) :
    allowance (d-1) (s-2*r) (t-2*r) q (weight (d-1)) N
      (rowError (η*N) (η*N) K (η*N) (η*N) D) (log 2) (η*N) K (η*N) C <
      surplus d q ζ β*N := by
  have hh := mul_le_mul_of_nonneg_right (P.cost hr) hn.le
  unfold allowance rowError
  linarith only [hh,hf,hk,hc,hd,mul_lt_mul_of_pos_right hg hn,
    mul_le_mul_of_nonneg_right hr' hn.le]

/-- The polynomial factor is absorbed after fixing the KL rate λ. -/
theorem class_absorption {k : ℝ} (hk : 0 < k) :
    ∀ᶠ n : ℕ in atTop, ∀ b : ℝ, 0 < b →
      (↑(n/2+2:ℕ):ℝ)*(b*exp (-(k*bits n))) ≤ b*exp (-(k/2)*bits n) := by
  let a := k/2 * log 2
  have ha : 0 < a := mul_pos (by positivity) (log_pos (by norm_num))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (4/a^2)),
    eventually_ge_atTop 2] with n hn hn'
  intro b hb
  have h₀ : (2:ℝ) ≤ n := by exact_mod_cast hn'
  have h₁ := mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity : 0 < a^2)).mp hn)
    (Nat.cast_nonneg (α:=ℝ) n)
  have h₂ : (↑(n/2+2:ℕ):ℝ) ≤ (n:ℝ)+2 := by
    exact_mod_cast (show n/2+2 ≤ n+2 by omega)
  have h₃ := pow_div_factorial_le_exp (a*n) (by positivity) 2
  rw [show Nat.factorial 2 = 2 by rfl,Nat.cast_ofNat] at h₃
  have h₄ : (↑(n/2+2:ℕ):ℝ) ≤ exp (a*n) := by linarith only [h₀,h₁,h₂,h₃]
  apply (mul_le_mul_of_nonneg_right h₄ (by positivity : 0 ≤ b*exp (-(k*bits n)))).trans_eq
  rw [mul_left_comm,←exp_add]
  congr 2
  unfold a bits
  ring

theorem Tail.exponential {Ω : Type*} [Fintype Ω] {P : Law Ω} {G : Ω → Prop}
    {p : Ω → ℝ} {A H k a M : ℝ}
    (hm : 0 ≤ M) (he : P.mass (fun x => G x ∧ exp (-A) < p x) ≤ M*exp (-a*N))
    (hA : A ≤ H*N) (hH : 0 ≤ H) (hn : 0 ≤ N)
    (hp : H*M*exp ((k-a)*N) ≤ η) :
    Tail P G (exp (k*N)) (η*N) A p := by
  refine ⟨_,he,?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_right hp hn)
  apply (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (max_le (mul_nonneg hH hn) hA)
        (mul_nonneg hm (exp_pos _).le)) (exp_pos _).le).trans_eq
  rw [sub_mul,sub_eq_add_neg,exp_add,neg_mul a N]
  ring

end IrregularPins
