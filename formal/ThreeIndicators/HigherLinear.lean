import ThreeIndicators.HigherMobius
import ThreeIndicators.HigherHolder
import Mathlib.Tactic.Ring

/-! Pointwise expansion at any membership set, including the empty set. -/

noncomputable section
namespace ThreeIndicators.Priority
open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p q : ℝ}

def weight (w h : ι → ℝ) (S : Finset ι) := ∑ i ∈ S, w i * h i

def transform (q : ℝ) (w h : ι → ℝ) (T : Finset ι) :=
  alternating (fun U => (weight w h U)^(-q⁻¹)) T

def coefficient (q : ℝ) (w h : ι → ℝ) (e : ι × Finset ι) :=
  w e.1 * (h e.1)^q⁻¹ * transform q w h e.2

omit [Fintype ι] [DecidableEq ι] in
theorem weight_nonneg {w h : ι → ℝ} (hw : ∀ i, 0 < w i) (hh : ∀ i, 0 < h i) (S : Finset ι) :
    0 ≤ weight w h S :=
  sum_nonneg fun i _ => (mul_pos (hw i) (hh i)).le

theorem incidence (S : Finset ι) (b : ι → ℝ) (f : Finset ι → ℝ) :
    ∑ e ∈ edges ι, (if e.1 ∈ S ∧ S ⊆ e.2 then b e.1 * alternating f e.2 else 0) =
      (∑ i ∈ S, b i) * f S := by
  rw [edges_sum]
  have hs : S = univ.filter fun i => i ∈ S := by ext; simp
  calc
    _ = ∑ i : ι, if i ∈ S then b i*f S else 0 := by
      apply sum_congr rfl
      intro i _
      by_cases hi : i ∈ S
      · rw [if_pos hi]
        calc
          _ = ∑ T : Finset ι, b i * (if S ⊆ T then alternating f T else 0) := by
            apply sum_congr rfl
            intro T _
            by_cases hST : S ⊆ T
            · simp [hi,hST,hST hi]
            · simp [hST]
          _ = _ := by rw [← mul_sum,inversion]
      · simp [hi]
    _ = _ := by rw [← sum_filter,← hs,sum_mul]

theorem scaled_coefficient {w h : ι → ℝ} (hpq : p.HolderConjugate q) (hh : ∀ i, 0 < h i)
    (e : ι × Finset ι) : coefficient q w h e * (h e.1)^p⁻¹ =
      w e.1 * h e.1 * transform q w h e.2 := by
  have he : (h e.1)^q⁻¹ * (h e.1)^p⁻¹ = h e.1 := by
    rw [← Real.rpow_add (hh e.1),hpq.symm.inv_add_inv_eq_one,Real.rpow_one]
  rw [coefficient,mul_right_comm,mul_assoc _ ((h e.1)^q⁻¹),he]

theorem pointwise {w h : ι → ℝ} (hpq : p.HolderConjugate q)
    (hw : ∀ i, 0 < w i) (hh : ∀ i, 0 < h i) (S : Finset ι) :
    ∑ e ∈ edges ι, (if e.1 ∈ S ∧ S ⊆ e.2 then
       coefficient q w h e * (h e.1)^p⁻¹ else 0) = (weight w h S)^p⁻¹ := by
  simp only [scaled_coefficient hpq hh]
  rw [show (∑ e ∈ edges ι, (if e.1 ∈ S ∧ S ⊆ e.2 then
      w e.1 * h e.1 * transform q w h e.2 else 0)) =
      weight w h S * (weight w h S)^(-q⁻¹) from
    incidence S (fun i => w i*h i) (fun T => (weight w h T)^(-q⁻¹))]
  rcases eq_or_lt_of_le (weight_nonneg hw hh S) with he|he
  · rw [← he,zero_mul,Real.zero_rpow hpq.inv_pos.ne']
  · calc
      _ = (weight w h S)^(1+ -q⁻¹) := by rw [Real.rpow_add he,Real.rpow_one]
      _ = _ := by rw [← sub_eq_add_neg,hpq.symm.one_sub_inv]

end ThreeIndicators.Priority
