import RareLevels.Table

/-! Sum the charges over the positive first levels, and retain
the entire first-free part without any charge. -/

noncomputable section
namespace RareLevels.Two
open Finset

variable {I : Type*} [Fintype I]
variable {p q A α γ τ : ℝ} {s t f g m : I → ℝ} {d₀ : Bool → Bool → ℝ}

def total (p q A α γ τ : ℝ) (s t f g m : I → ℝ) (d₀ : Bool → Bool → ℝ) :=
  A + firstFree p q α γ τ d₀ +
    ∑ i, levelGain p q α γ (s i) (t i) (f i) (g i) (m i)

def quota (p q α γ : ℝ) (a : ℕ) :=
  1 + (1-1/q)*q^(p-1)*a*(α+γ)

def vector (q A : ℝ) (s t f g m : I → ℝ) (d₀ : Bool → Bool → ℝ) (c j : Bool) :=
  ∑ i, slot q A s t f g m d₀ i c j

theorem sum_slots (hpq : p.HolderConjugate q) (A α γ τ : ℝ)
    (hd : ∀ c j, 0 ≤ d₀ c j) (s t f g m : I → ℝ) :
    ∑ c, ∑ j, vector q A s t f g m d₀ c j * direction p q α γ τ c j =
      firstFree p q α γ τ d₀ +
      ∑ i, ∑ c, ∑ j, slot q A s t f g m d₀ (some i) c j * direction p q α γ τ c j := by
  simp only [vector,Finset.sum_mul]
  simp only [Fintype.sum_option,slot_none hpq A hd,sum_add_distrib,
    firstFree]
  congr 1
  rw [sum_comm (f := fun i c => ∑ j,
    slot q A s t f g m d₀ (some i) c j * direction p q α γ τ c j)]
  refine sum_congr rfl fun _ _ => ?_
  rw [sum_comm]

theorem sum_charge (hpq : p.HolderConjugate q) (ha : 0 < A)
    (hα : 0 < α) (hγ : 0 < γ) (hs : ∀ i, 0 < s i) (ht : ∀ i, 0 < t i)
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) (hm : ∀ i, 0 ≤ m i)
    (hd : ∀ c j, 0 ≤ d₀ c j) (hτ : compatible p α γ τ s t) :
    total p q A α γ τ s t f g m d₀ ≤
      A * quota p q α γ (Fintype.card I) +
      ∑ c, ∑ j, vector q A s t f g m d₀ c j * direction p q α γ τ c j := by
  have h₁ := sum_le_sum (s := univ) fun i _ =>
    slot_charge hpq ha hα hγ hs ht hf hg hm hτ d₀ i
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,unit] at h₁
  rw [sum_slots hpq A α γ τ hd,total,quota]
  linarith only [h₁]

omit [Fintype I] in
theorem gain_nonneg (hpq : p.HolderConjugate q) {a r : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) :
    0 ≤ gain (1/q) a r := by
  have h : 1/q ≤ 1 := (div_le_one hpq.symm.pos).mpr hpq.symm.lt.le
  exact mul_nonneg hr (sub_nonneg.mpr
    (Real.one_le_rpow (by linarith : 1 ≤ 1+a) (sub_nonneg.mpr h)))

theorem total_nonneg (hpq : p.HolderConjugate q) (ha : 0 < A)
    (hα : 0 < α) (hγ : 0 < γ) (hs : ∀ i, 0 < s i) (ht : ∀ i, 0 < t i)
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) (hm : ∀ i, 0 ≤ m i)
    (hd : ∀ c j, 0 ≤ d₀ c j) (hτ : τ ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ total p q A α γ τ s t f g m d₀ := by
  have h₀ := direction_nonneg hpq hα hγ hτ
  have h₁ : 0 ≤ firstFree p q α γ τ d₀ :=
    sum_nonneg fun c _ => sum_nonneg fun j _ => mul_nonneg (hd c j) (h₀ c j)
  refine add_nonneg (add_nonneg ha.le h₁) (sum_nonneg fun i _ => ?_)
  have hl := (rate_pos p hα (hs i)).le
  have hr := (rate_pos p hγ (ht i)).le
  exact add_nonneg (add_nonneg (gain_nonneg hpq hl (hf i)) (gain_nonneg hpq hr (hg i)))
    (gain_nonneg hpq (add_nonneg hl hr) (hm i))

end RareLevels.Two
