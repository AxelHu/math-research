import EntropySubgroups.Loss.Row

/-!
# An entropy cost for losing the lift

At three integer translates with the same residue the logarithmic
reference term cancels. The second difference of the remaining cost
is exactly quadratic. Both outer translates receive mass from a
single Gaussian law, even when that law is much narrower than the period.
-/

noncomputable section

open Real
namespace EntropySubgroups.Loss
open Theta Residue

variable {s t r : ℝ}

theorem paired_mass (s : ℝ) (x m : ℤ) :
    law s (x-m) * law s (x+m) = exp (-((m:ℝ)^2) / s^2) * law s x ^ 2 := by
  unfold law kernel
  rw [div_pow, div_mul_div_comm, ← exp_add, ← exp_nat_mul, ← mul_div_assoc, ← exp_add]
  rw [← sq (partition s)]
  congr 2
  push_cast
  ring

private theorem min_mass {a b c w : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hw : 0 < w) (h : a*b = w*c^2) :
    w * (c-(a+b)/4) ≤ min a b := by
  have hleft : w * (c-(a+b)/4) ≤ a := by
    apply le_of_mul_le_mul_left _ ha
    nlinarith only [congrArg (fun z => w * z) h, sq_nonneg (a - w*c/2),
      mul_nonneg hw.le (sq_nonneg a)]
  have hright : w * (c-(a+b)/4) ≤ b := by
    apply le_of_mul_le_mul_left _ hb
    nlinarith only [congrArg (fun z => w * z) h, sq_nonneg (b - w*c/2),
      mul_nonneg hw.le (sq_nonneg b)]
  exact le_min hleft hright

theorem translate_cost (hs : 0 < s) {A : ℤ → ℝ} {M : ℝ}
    (hpos : ∀ x, 0 ≤ A x) (hsum : HasSum (fun x => law s x * A x) M)
    {d : ℝ} (hd : 0 ≤ d) (m : ℤ) (hstep : ∀ x, d ≤ A (x-m) + A (x+m)) :
    exp (-((m:ℝ)^2) / s^2) * d / 4 ≤ M := by
  let w := exp (-((m:ℝ)^2) / s^2)
  have hw : 0 < w := exp_pos _
  have hm := (Equiv.subRight m).hasSum_iff.mpr (law_hasSum hs)
  have hp := (Equiv.addRight m).hasSum_iff.mpr (law_hasSum hs)
  have h1 := (((law_hasSum hs).sub ((hm.add hp).div_const 4)).mul_left w).mul_right d
  have h2 := ((Equiv.subRight m).hasSum_iff.mpr hsum).add
    ((Equiv.addRight m).hasSum_iff.mpr hsum)
  have h := hasSum_le (fun x => ?_) h1 h2
  · change w * d / 4 ≤ M
    linarith only [h]
  change w * (law s x - (law s (x-m) + law s (x+m))/4) * d ≤
    law s (x-m) * A (x-m) + law s (x+m) * A (x+m)
  have ha := law_pos hs (x-m)
  have hb := law_pos hs (x+m)
  have hl := min_mass ha hb hw (paired_mass s x m)
  refine (mul_le_mul hl (hstep x) hd (le_min ha.le hb.le)).trans ?_
  rw [mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) (hpos _))
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (hpos _))

variable (p : ℕ) [NeZero p]

theorem row_step (ht : 0 < t) (hr : 0 < r) (m : ℤ) (hm : (m : ZMod p) = 0) (x : ℤ) :
    (m : ℝ)^2 / r^2 ≤ rowLoss p t r (x-m) + rowLoss p t r (x+m) := by
  have h : rowLoss p t r (x-m) + rowLoss p t r (x+m) =
      (m : ℝ)^2 / r^2 + 2 * rowLoss p t r x := by
    simp only [rowLoss, Int.cast_sub, Int.cast_add, hm, add_zero, sub_zero]
    ring
  rw [h]
  exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (rowLoss_nonneg p ht hr _))

theorem multiple (hs : 0 < s) :
    ∃ m : ℤ, (m : ZMod p) = 0 ∧ s ≤ (m:ℝ) ∧ (m:ℝ) ≤ s + p := by
  have hp : 0 < (p : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  let n := ⌈s/(p:ℝ)⌉₊
  refine ⟨↑(n*p), by simp, ?_, ?_⟩
  · push_cast
    exact (div_le_iff₀ hp).mp (Nat.le_ceil _)
  · push_cast
    have hh : (n:ℝ) < s / (p:ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    simpa only [add_mul, div_mul_cancel₀ _ hp.ne', one_mul] using
      (mul_le_mul_of_nonneg_right hh.le hp.le)

theorem wrap_cost (hs : 0 < s) (ht : 0 < t) (hr : 0 < r) (hr' : r^2 ≤ 2*s^2)
    {M : ℝ} (h : HasSum (fun x => law s x * rowLoss p t r x) M) :
    exp (-((1+(p:ℝ)/s)^2)) / 8 ≤ M := by
  obtain ⟨m,hm,hlo,hhi⟩ := multiple p hs
  have h₁ : 1 / 2 ≤ (m : ℝ)^2 / r^2 := by
    rw [le_div_iff₀ (by positivity : 0 < r^2)]
    linarith only [hr', pow_le_pow_left₀ hs.le hlo 2]
  have h₂ : (m:ℝ)^2/s^2 ≤ (1+(p:ℝ)/s)^2 := by
    rw [← div_pow]
    refine pow_le_pow_left₀ (div_nonneg (hs.le.trans hlo) hs.le) ?_ _
    rw [div_le_iff₀ hs, add_mul, div_mul_cancel₀ _ hs.ne', one_mul]
    exact hhi
  have hh := translate_cost hs (rowLoss_nonneg p ht hr) h
    (by norm_num : (0:ℝ) ≤ 1/2) m (fun x => h₁.trans (row_step p ht hr m hm x))
  rw [neg_div] at hh
  linarith only [hh, exp_le_exp.mpr (neg_le_neg h₂)]

end EntropySubgroups.Loss
