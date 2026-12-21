import PairedEntropy.Exponential

/-! Summing the rare-event tests spends the forward KL budget once, with no square-root loss. -/

noncomputable section
open Finset SpreadProjections PinnedProfiles Real
open scoped Classical

namespace PairedEntropy


variable {Ω I : Type*} [Fintype Ω] [Fintype I] (ν μ : Law Ω)
  {J : ℕ} (f : ℕ → Ω → I)

theorem total_cost (hac : ν.Dominated μ) (hn : Nested f J) :
    (∑ i ∈ range J, ν.ev (ν.localCost μ (f i) (f (i+1)))) ≤ ν.kl μ := by
  have he (i) (hi : i ∈ range J) :
      ν.ev (ν.localCost μ (f i) (f (i+1))) = ν.cost μ (f (i+1)) - ν.cost μ (f i) :=
    ν.chain_rule μ hac (hn _ _ (Nat.le_succ i) (mem_range.mp hi))
  rw [sum_congr rfl he,sum_range_sub (fun i => ν.cost μ (f i))]
  exact sub_le_iff_le_add.mpr (le_add_of_le_of_nonneg (ν.cost_le μ hac _) (ν.cost_nonneg μ hac _))

theorem light_posterior {D p : ℝ} (hf : Fanout f J D) (hp : 0 ≤ p)
    {i : ℕ} (hi : i < J) (x) (hx : 0 < μ.w x) :
    (μ.fibre (f i) (f i x)).mass (light μ f p i) ≤ D*p := by
  rw [Law.fibre, Law.posterior_mass _ _ _ (μ.massAt_pos (f i) hx)]
  exact (div_le_iff₀ (μ.massAt_pos (f i) hx)).mpr (light_cell μ f hf hp hi (f i x))

theorem light_charge (hac : ν.Dominated μ) (hn : Nested f J) {D p b : ℝ}
    (hf : Fanout f J D) (hp : 0 ≤ p) (hb : 0 ≤ b) :
    b*(∑ i ∈ range J, ν.mass (light μ f p i)) ≤ ν.kl μ + J*((exp b-1)*(D*p)) := by
  rw [mul_sum]
  have h := sum_le_sum (s:=range J) fun i hi =>
    exp_child ν μ hac (f i) (f (i+1)) _ (light_known μ f hn p (mem_range.mp hi)) hb
      (light_posterior μ f hf hp (mem_range.mp hi))
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at h
  exact h.trans (add_le_add (total_cost ν μ f hac hn) le_rfl)

/-- With B = exp b and threshold B^(-d-2), the light event costs
d KL + d J / B in the space entropy bound. -/
theorem light_spatial (hac : ν.Dominated μ) (hn : Nested f J) {d b p : ℝ}
    (hf : Fanout f J (exp (d*b))) (hp : 0 ≤ p)
    (hcap : exp (d*b) * p ≤ exp (-(2*b))) (hd : 0 ≤ d) (hb : 0 ≤ b) :
    d*b*(∑ i ∈ range J, ν.mass (light μ f p i)) ≤
      d*ν.kl μ + d*J*exp (-b) := by
  have h := light_charge ν μ f hac hn hf hp hb
  have h₁ : (exp b-1)*(exp (d*b)*p) ≤ exp (-b) := by
    refine (mul_le_mul (sub_le_self _ zero_le_one) hcap
      (mul_nonneg (exp_pos _).le hp) (exp_pos _).le).trans_eq ?_
    rw [←exp_add,show b + -(2*b) = -b by ring]
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left (h.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α:=ℝ) J)))) hd).trans_eq ?_
  ring

end PairedEntropy
