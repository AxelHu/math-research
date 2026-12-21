import EntropyIncrements.MeanPower

/-!
# Arithmetic mean and deletion estimates at every order
-/

open Finset Filter Real
open scoped Topology
noncomputable section

namespace EntropyIncrements

variable {J : Type*} [Fintype J] {w L : J → ℝ} {m H h : ℝ}

namespace RealData

variable (A : RealData w H L)

include A

theorem mean_gain (hm : 0 ≤ m) (hw : ∑ j, w j = exp (2*h))
    (hl : ∑ j, w j * L j = (∑ j, w j) * m) :
    h*(1-exp (-m)) ≤ increment m h ∧ increment m h ≤ H-m := by
  refine ⟨increment_lower hm h, (gain_iff hm A.full.terminal h).1.mp ?_⟩
  rw [← hw]
  exact (aggregate_power A.weight hm hl).trans A.exact_power

theorem common_gain (hm : 0 < m) (hh : 0 < h) (hw : ∑ j, w j = exp (2*h))
    (hl : ∀ j, L j = m) (hd : ∀ j, Differentiable ℝ (A.part j).M) :
    h*(1-exp (-m)) ≤ increment m h ∧ increment m h < H-m := by
  have he : ∑ j, w j * L j = (∑ j, w j) * m := by simp_rw [hl,← sum_mul]
  obtain ⟨h₁,h₂⟩ := A.mean_gain hm.le hw he
  have hg : 0 < h*(1-exp (-m)) :=
    mul_pos hh (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hm)))
  have hlt := sub_pos.mp (hg.trans_le (h₁.trans h₂))
  have ex : ∃ j, 0 < w j := by
    by_contra! hn
    have hz := sum_nonpos (s := univ) (fun j _ => hn j)
    exact (exp_pos _).not_ge (hw ▸ hz)
  obtain ⟨j,hj⟩ := ex
  have hs := A.strict_power j hj (by rwa [hl]) (by rwa [hl]) (hd j)
  refine ⟨h₁,(gain_iff hm.le A.full.terminal h).2.mp ?_⟩
  simp_rw [hl,← sum_mul,hw] at hs
  exact hs

/-- The order is unrestricted. The time parameter for deleting one
of n+1 terms is half the log of the total packing weight. -/
theorem deletions {n : ℕ} (hn : 0 < n)
    (hc : Fintype.card J = n+1) (hw : ∀ j, w j = 1/(n:ℝ))
    (hm : 0 < m) (hl : ∀ j, L j = m)
    (hd : ∀ j, Differentiable ℝ (A.part j).M) :
    let s := log (1+1/(n:ℝ))/2
    s*(1-exp (-m)) ≤ increment m s ∧ increment m s < H-m := by
  intro s
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hp : 1 < 1+1/(n:ℝ) := lt_add_of_pos_right _ (by positivity)
  apply A.common_gain hm (half_pos (Real.log_pos hp)) _ hl hd
  simp_rw [hw,sum_const,card_univ,hc,nsmul_eq_mul]
  rw [Nat.cast_add,Nat.cast_one,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),
    exp_log (by positivity)]
  field_simp

end RealData
end EntropyIncrements
