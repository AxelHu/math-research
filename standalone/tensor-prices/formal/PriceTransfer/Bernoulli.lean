module
public import PriceTransfer.Slice
public import PriceTransfer.Masks

@[expose] public section

/-!
# The random coordinate mask

Each slot is exposed independently with probability exp(-2).
A representative of the quotient label yields the coverage probability.
For the other estimate, the independent masks preserve a fixed
fraction of each unexposed deficit.
-/

namespace PhasePrices.Transfer

noncomputable section
open Finset

open scoped BigOperators

def rate := Real.exp (-2)
def coin (b : Bool) := if b then rate else 1 - rate
def costRate := (1 - rate) / 2

lemma rate_pos : 0 < rate := Real.exp_pos _
lemma rate_lt : rate < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
lemma costRate_pos : 0 < costRate := half_pos (sub_pos.mpr rate_lt)

lemma coin_nonneg (b : Bool) : 0 ≤ coin b := by
  cases b
  · exact sub_nonneg.mpr rate_lt.le
  · exact rate_pos.le

variable {I W : Type*} [Fintype I] [DecidableEq I] [AddCommGroup W] [DecidableEq W]

def maskMass (s : I → Bool) : ℝ := ∏ i, coin (s i)
def penalty (r : I → ℝ) (s : I → Bool) : ℝ :=
  ∏ i, if s i then 1 else Real.exp (-(r i))

omit [DecidableEq I] in
lemma maskMass_nonneg (s : I → Bool) : 0 ≤ maskMass s :=
  prod_nonneg fun _ _ => coin_nonneg _

theorem mask_total : ∑ s : I → Bool, maskMass s = 1 := by
  unfold maskMass
  rw [← Fintype.prod_sum (fun (_ : I) b => coin b)]
  simp [coin]

/-- Weight of a prescribed subset of coordinates being exposed. -/
theorem mask_cover (v : I → W) (f : (I → Bool) → ℝ) (hf : ∀ s, 0 ≤ f s)
    (hc : ∀ s, (∀ i, v i ≠ 0 → s i = true) → f s = 1) :
    Real.exp (-weight v) ^ 2 ≤ ∑ s, maskMass s * f s := by
  let u (i : I) (b : Bool) := if v i = 0 ∨ b = true then coin b else 0
  have hu (i : I) : ∑ b, u i b = Real.exp (-2 * (if v i = 0 then (0 : ℝ) else 1)) := by
    by_cases h : v i = 0
    · simp [u, coin, h]
    · simp [u, coin, h, rate]
  have he : Real.exp (-weight v) ^ 2 = ∑ s : I → Bool, ∏ i, u i (s i) := by
    rw [← Fintype.prod_sum u, sq, ← Real.exp_add, weight]
    simp_rw [hu]
    rw [← Real.exp_sum, ← mul_sum]
    congr 1
    ring
  rw [he]
  apply sum_le_sum
  intro s _
  by_cases h : ∀ i, v i ≠ 0 → s i = true
  · rw [hc s h, mul_one, maskMass]
    apply le_of_eq
    apply prod_congr rfl
    intro i _
    exact ite_eq_left (or_iff_not_imp_left.mpr (h i))
  · push Not at h
    obtain ⟨i, hi, hs⟩ := h
    rw [prod_eq_zero (mem_univ i) (show u i (s i) = 0 from by simp [u, hi, hs])]
    exact mul_nonneg (maskMass_nonneg s) (hf s)

private lemma coin_decay {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    (∑ b : Bool, coin b * (if b then 1 else Real.exp (-r))) ≤
      Real.exp (-costRate * r) := by
  rw [Fintype.sum_bool]
  change rate * 1 + (1 - rate) * Real.exp (-r) ≤ _
  have h : Real.exp (-r) ≤ 1 - r / 2 := by
    rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
    have aux := mul_le_mul_of_nonneg_left (Real.add_one_le_exp r)
      (show 0 ≤ 1 - r / 2 by linarith)
    nlinarith
  refine le_trans ?_ (Real.add_one_le_exp _)
  unfold costRate
  nlinarith [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr rate_lt.le)]

theorem mask_decay (r : I → ℝ) (h0 : ∀ i, 0 ≤ r i) (h1 : ∀ i, r i ≤ 1) :
    ∑ s, maskMass s * penalty r s ≤ Real.exp (-costRate * ∑ i, r i) := by
  simp only [maskMass, penalty, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i b => coin b * (if b then 1 else Real.exp (-(r i)))),
    mul_sum, Real.exp_sum]
  refine prod_le_prod₀ ?_ (fun i _ => coin_decay (h0 i) (h1 i))
  exact fun i _ => sum_nonneg fun b _ => mul_nonneg (coin_nonneg b) (by split <;> positivity)

variable {X : Type*} [AddCommGroup X]
    {Y : (I → Bool) → Type*} [∀ s, AddCommGroup (Y s)] [∀ s, Fintype (Y s)]

theorem profile_coverage (u : ∀ s, Y s →+ X) (ψ : Dual X) (v : I → W)
    (h : ∀ s, (∀ i, v i ≠ 0 → s i = true) → ∀ y, ψ (u s y) = 1) :
    Real.exp (-weight v) ^ 2 ≤ ∑ s, maskMass s * keep (u s) ψ := by
  classical
  apply mask_cover v _ (fun s => sq_nonneg _)
  intro s hs
  simp [h s hs]

theorem slice_decay (u : ∀ s, Y s →+ X) (F : X → ℂ) (x : X) (r : I → ℝ)
    (h0 : ∀ i, 0 ≤ r i) (h1 : ∀ i, r i ≤ 1) (B : ℝ)
    (h : ∀ s, ‖slice (u s) F x‖ ^ 2 ≤ Real.exp B * penalty r s) :
    ∑ s, maskMass s * ‖slice (u s) F x‖ ^ 2 ≤
      Real.exp (B - costRate * ∑ i, r i) := by
  rw [sub_eq_add_neg, ← neg_mul, Real.exp_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mask_decay r h0 h1) (Real.exp_pos _).le)
  rw [mul_sum]
  exact sum_le_sum fun s _ => by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h s) (maskMass_nonneg s)

end
end PhasePrices.Transfer
