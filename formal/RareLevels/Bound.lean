import RareLevels.Sum

/-!
The finite two-indicator estimate. For each of the two comparison
regions one may send an arbitrary subset of its groups to their rare
winners, leaving the rest in column one. These are the only assignment
inequalities used. The weights in this theorem are (1,α,γ).
-/

noncomputable section
namespace RareLevels.Two
open Finset

variable {I : Type*} [Fintype I]
variable {p q A α γ τ : ℝ} {s t f g m : I → ℝ} {d₀ : Bool → Bool → ℝ}

def feasible (q A : ℝ) (s t f g m : I → ℝ) (d₀ : Bool → Bool → ℝ) : Prop :=
  ∀ (c : Bool) (S : Bool → Finset (Option I)),
    let v := size s t f g m d₀ c
    let loss := ∑ j, ∑ i ∈ S j, ratio s t j i * v j i
    loss ≤ A ∧ (A-loss)^q + ∑ j, (∑ i ∈ S j, v j i)^q ≤ 1

omit [Fintype I] in
theorem axis_cost (hq : 1 < q) (h : feasible q A s t f g m d₀) : A^q ≤ 1 := by
  have h₁ := (h true (fun _ => ∅)).2
  simpa [Real.zero_rpow (zero_lt_one.trans hq).ne'] using h₁

theorem vector_cost (hq : 1 < q) (ha : 0 < A)
    (hs : ∀ i, 0 < s i) (ht : ∀ i, 0 < t i)
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) (hm : ∀ i, 0 ≤ m i)
    (hd : ∀ c j, 0 ≤ d₀ c j)
    (h : feasible q A s t f g m d₀) (c : Bool) :
    ∑ j, vector q A s t f g m d₀ c j ^ q ≤ 1-A^q := by
  let d := size s t f g m d₀ c
  have h₁ := h c (fun j => active q A (ratio s t j) (d j))
  exact adaptive_deletion hq ha.le (ratio_nonneg hs ht)
    (size_nonneg hs ht hf hg hm hd c) h₁.1 h₁.2

theorem paired_bound (hpq : p.HolderConjugate q) (ha : 0 < A)
    (hα : 0 < α) (hγ : 0 < γ) (hτ : τ ∈ Set.Icc (0:ℝ) 1)
    (hs : ∀ i, 0 < s i) (ht : ∀ i, 0 < t i)
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) (hm : ∀ i, 0 ≤ m i)
    (hd : ∀ c j, 0 ≤ d₀ c j) (hc : compatible p α γ τ s t)
    (h : feasible q A s t f g m d₀) :
    (total p q A α γ τ s t f g m d₀)^p ≤
      (quota p q α γ (Fintype.card I))^p +
        (∑ c, norm p (direction p q α γ τ c))^p := by
  have h₀ : 0 ≤ 1-1/q :=
    sub_nonneg.mpr ((div_le_one hpq.symm.pos).mpr hpq.symm.lt.le)
  have h₁ : 0 ≤ quota p q α γ (Fintype.card I) := by
    have hq := hpq.symm.pos
    unfold quota
    positivity
  have h₂ := direction_nonneg hpq hα hγ hτ
  have h₃ := sum_nonneg (s := univ) fun c _ => norm_nonneg p (h₂ c)
  have h₄ (c j : Bool) : 0 ≤ vector q A s t f g m d₀ c j :=
    sum_nonneg fun _ _ => le_max_right _ _
  have h₅ := vector_cost hpq.symm.lt ha hs ht hf hg hm hd h
  have h₆ := dots_bound hpq h₄ h₂ h₅
  have h₇ := sum_charge hpq ha hα hγ hs ht hf hg hm hd hc
  exact two_term hpq ha.le (axis_cost hpq.symm.lt h) h₁ h₃
    (total_nonneg hpq ha hα hγ hs ht hf hg hm hd hτ)
    (h₇.trans (add_le_add_right h₆ _))

end RareLevels.Two
