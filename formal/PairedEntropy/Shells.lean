import PairedEntropy.Swap

/-! Dyadic shell summation with a collision exponent and a possibly different pin exponent. -/

noncomputable section
open Finset SpreadProjections PinnedProfiles Real
open scoped Classical

namespace PairedEntropy


theorem geo_sum {r : ℝ} (hr : 0 < r) (W : ℕ) :
    (∑ i ∈ range (W+1), exp (-r*i)) ≤ 1/(1-exp (-r)) := by
  have hp : 0 < 1-exp (-r) := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hr))
  rw [le_div_iff₀ hp,sum_mul]
  have ht (i : ℕ) (_ : i ∈ range (W+1)) :
      exp (-r*i) * (1-exp (-r)) = -(exp (-r*((i+1:ℕ):ℝ)) - exp (-r*i)) := by
    rw [Nat.cast_add,Nat.cast_one,mul_add,mul_one,exp_add]
    ring
  rw [sum_congr rfl ht,sum_neg_distrib,sum_range_sub (fun i => exp (-r*i)),Nat.cast_zero,
    mul_zero,exp_zero]
  linarith only [exp_pos (-r*((W+1:ℕ):ℝ))]

variable {X Θ G K : Type*} [Fintype X] [Fintype Θ]

theorem shell_sum (ν : Law Θ) (Y : Θ → ℝ) (h : Θ → ℕ) {W : ℕ}
    {A H q r : ℝ} (ha : 0 ≤ A) (hh : 0 ≤ H) (hr : 0 < r)
    (hs : ∀ u, 0 < ν.w u → h u ≤ W)
    (hc : ∀ u, 0 < ν.w u → Y u ≤ A * exp (-q*((W:ℝ)-h u)))
    (hm : ∀ i ≤ W, ν.mass (fun u => h u = i) ≤ H * exp (-(q+r)*i)) :
    ν.ev Y ≤ A * H * exp (-q*W) * (1/(1-exp (-r))) := by
  let F (i : ℕ) (u : Θ) := A * exp (-q*((W:ℝ)-i)) * mark (h u = i)
  have hl : ν.ev Y ≤ ∑ i ∈ range (W+1), ν.ev (F i) := by
    rw [←ν.ev_sum]
    apply ν.ev_mono
    intro u hu
    have hi := mem_range.mpr (Nat.lt_succ_of_le (hs u hu))
    simpa [F,mark,hi] using hc u hu
  have he (i : ℕ) (hi : i ∈ range (W+1)) :
      ν.ev (F i) ≤ A * H * exp (-q*W) * exp (-r*i) := by
    unfold F
    rw [Law.ev_scale,Law.ev_indicator]
    apply (mul_le_mul_of_nonneg_left (hm i (Nat.le_of_lt_succ (mem_range.mp hi)))
      (mul_nonneg ha (exp_pos _).le)).trans_eq
    rw [mul_mul_mul_comm,← exp_add,mul_assoc (A*H),← exp_add]
    congr 2
    ring
  refine hl.trans ((sum_le_sum he).trans ?_)
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (geo_sum hr W) (by positivity)

/-- A tail estimate under the original product law follows even if the
hypotheses are imposed only on pins in the projection of E. -/
theorem reverse_cap (ρ : Law X) (κ : Law Θ) (E : X × Θ → Prop) (V : Θ → G)
    (g : X × Θ → K) {W : ℕ} {A H q r : ℝ} (ha : 0 ≤ A) (hh : 0 ≤ H) (hr : 0 < r)
    (hs : ∀ t, 0 < κ.w t → (∃ x, E (x,t)) →
      ∃ h : Θ → ℕ,
        (∀ u, 0 < (κ.fibre V (V t)).w u → h u ≤ W) ∧
        (∀ u, 0 < (κ.fibre V (V t)).w u → cap ρ E g t u ≤ A * exp (-q*((W:ℝ)-h u))) ∧
        ∀ i ≤ W, (κ.fibre V (V t)).mass (fun u => h u = i) ≤ H * exp (-(q+r)*i)) :
    collision ρ κ E V g ≤ A * H * exp (-q*W) * (1/(1-exp (-r))) := by
  rw [collision_eq, ← κ.ev_const (A * H * exp (-q*W) * (1/(1-exp (-r))))]
  apply κ.ev_mono
  intro t ht
  by_cases he : ∃ x, E (x,t)
  · obtain ⟨h,h₁,h₂,h₃⟩ := hs t ht he
    exact shell_sum _ _ h ha hh hr h₁ h₂ h₃
  rw [zero_cap _ _ _ _ _ he]
  have hp : 0 < 1-exp (-r) := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hr))
  positivity

end PairedEntropy
