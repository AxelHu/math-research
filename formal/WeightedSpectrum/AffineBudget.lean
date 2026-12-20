import WeightedSpectrum.AffinePrefix

/-! The suffix is charged to its spatial interval. A nonnegative
terminal balance makes its spatial cost no larger than the same
multiplicative budget used for the record prefix. -/

noncomputable section
namespace WeightedSpectrum.Affine.System
variable (S : System)

def highBudget : ℝ := 3 * S.b / (2 * (S.d : ℝ))

def lowBudget : ℝ := 2 * S.d

def budget (h l : ℕ) : ℝ := S.highBudget^h * S.lowBudget^l

theorem lowBudget_ge : 1 ≤ S.lowBudget := by
  have h : (2 : ℝ) ≤ S.d := by exact_mod_cast S.d_two
  unfold lowBudget
  linarith

theorem highBudget_ge : 1 ≤ S.highBudget := by
  have h : (S.d : ℝ) < S.b := by exact_mod_cast S.d_lt.trans S.a_lt
  have hd := S.d_real
  apply (le_div_iff₀ (by positivity : 0 < 2 * (S.d : ℝ))).mpr
  linarith

theorem budget_ge (h l : ℕ) : 1 ≤ S.budget h l :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ S.highBudget_ge) (one_le_pow₀ S.lowBudget_ge)

theorem budget_add (h l h' l' : ℕ) :
    S.budget (h+h') (l+l') = S.budget h l * S.budget h' l' := by
  simp only [budget, pow_add]
  ring

theorem starts_budget (k l : ℕ) :
    ((S.starts l k).card : ℝ) ≤ S.budget k (k+l) := by
  have he : S.highBudget * S.lowBudget = 3 * S.b :=
    div_mul_cancel₀ _ (mul_ne_zero (by norm_num) S.d_real.ne')
  rw [budget, pow_add, ← mul_assoc, ← mul_pow, he, lowBudget]
  exact_mod_cast S.starts_card l k

theorem terminal_bound {h l : ℕ} (hh : l ≤ h) :
    1 ≤ S.ratio h l * S.budget h l := by
  have ha := S.a_real
  have hb := S.b_real
  have hd := S.d_real
  have hda : (S.d : ℝ) < S.a := by exact_mod_cast S.d_lt
  have hhigh : 1 ≤ ((S.a : ℝ)/S.b) * S.highBudget := by
    unfold highBudget
    field_simp
    nlinarith
  have hpair : ((S.a : ℝ)/S.b * S.highBudget) * ((1/(S.a : ℝ)) * S.lowBudget) = 3 := by
    unfold highBudget lowBudget
    field_simp
  calc
    _ ≤ (((S.a : ℝ)/S.b) * S.highBudget)^(h-l) * (3:ℝ)^l :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hhigh) (one_le_pow₀ (by norm_num))
    _ = _ := by
      rw [← hpair, mul_pow _ _ l, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hh, mul_pow,
        mul_pow, ratio, budget]
      ring

theorem suffix_budget {k l h j : ℕ} {R : ℝ} (hj : j ≤ h)
    (hr : R * S.ratio (k+h) (k+l+j) ≤ 1) :
    R * S.ratio k (k+l) ≤ S.budget h j := by
  rw [ratio_add, ← mul_assoc] at hr
  apply le_of_mul_le_mul_right _ (S.ratio_pos h j)
  exact hr.trans ((S.terminal_bound hj).trans_eq (mul_comm _ _))

end WeightedSpectrum.Affine.System
