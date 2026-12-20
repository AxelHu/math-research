import RareLevels.Powers

/-!
Deletion in a whole column. The cap is charged to the decrease in
the q-th power of the total, so no differentiability argument about
a sum of q-th powers is necessary.
-/

noncomputable section
namespace RareLevels
open Finset

variable {I : Type*} {p q A : ℝ}

theorem grouped_drop (hq : 2 ≤ q) (S : Finset I) (d L : I → ℝ)
    (hL : ∀ i ∈ S, 0 ≤ L i) (hd : ∀ i ∈ S, L i ≤ d i) :
    ∑ i ∈ S, L i^(q-1)*d i ≤
      (∑ i ∈ S, d i)^q - (∑ i ∈ S, (d i-L i))^q := by
  have hd₀ (i : I) (hi : i ∈ S) := (hL i hi).trans (hd i hi)
  have h₁ := sum_nonneg (s := S) (fun i hi => sub_nonneg.mpr (hd i hi))
  have h₂ : ∑ i ∈ S, (d i-L i) ≤ ∑ i ∈ S, d i :=
    sum_le_sum fun i hi => sub_le_self _ (hL i hi)
  apply le_trans _ (cost_drop (q := q) (by linarith) h₁ h₂)
  rw [sum_sub_distrib,sub_sub_cancel,Finset.sum_mul]
  refine sum_le_sum fun i hi => (swap_power hq (hL i hi) (hd i hi)).trans ?_
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (hd₀ i hi) (single_le_sum hd₀ hi) (by linarith)) (hL i hi)

variable [Fintype I]

def selected (p q A : ℝ) (s d : I → ℝ) :=
  Finset.univ.filter fun i => cap p q A (s i) < d i

def assigned (p q A : ℝ) (s d : I → ℝ) :=
  ∑ i ∈ selected p q A s d, d i

def firstLoss (p q A : ℝ) (s d : I → ℝ) :=
  ∑ i ∈ selected p q A s d, s i * d i

def residual (p q A : ℝ) (s d : I → ℝ) :=
  ∑ i, max (d i - cap p q A (s i)) 0

theorem residual_eq (p q A : ℝ) (s d : I → ℝ) :
    residual p q A s d = ∑ i ∈ selected p q A s d, (d i - cap p q A (s i)) := by
  rw [residual,selected,Finset.sum_filter]
  refine sum_congr rfl fun i _ => ?_
  split
  · rename_i he
    exact max_eq_left (sub_nonneg.mpr he.le)
  · rename_i he
    exact max_eq_right (sub_nonpos.mpr (le_of_not_gt he))

theorem column_drop (hpq : p.HolderConjugate q) (hq : 2 ≤ q)
    (ha : 0 ≤ A) {s : I → ℝ} (hs : ∀ i, 0 ≤ s i) (d : I → ℝ) :
    q*A^(q-1) * firstLoss p q A s d ≤
      (assigned p q A s d)^q - (residual p q A s d)^q := by
  let S := selected p q A s d
  have hL (i : I) (_ : i ∈ S) : 0 ≤ cap p q A (s i) :=
    mul_nonneg ha (Real.rpow_nonneg (mul_nonneg hpq.symm.pos.le (hs i)) _)
  have hd (i : I) (hi : i ∈ S) : cap p q A (s i) ≤ d i :=
    (Finset.mem_filter.mp hi).2.le
  rw [assigned,residual_eq,firstLoss,Finset.mul_sum]
  apply le_trans _ (grouped_drop hq S d (fun i => cap p q A (s i)) hL hd)
  exact Finset.sum_le_sum fun i _ => by rw [cap_power hpq ha (hs i),← mul_assoc (q*A^(q-1))]

theorem full_deletion {J : Type*} [Fintype J]
    (hpq : p.HolderConjugate q) (hq : 2 ≤ q) (ha : 0 ≤ A)
    {s d : J → I → ℝ} (hs : ∀ j i, 0 ≤ s j i) (hd : ∀ j i, 0 ≤ d j i)
    (h₀ : (∑ j, firstLoss p q A (s j) (d j)) ≤ A)
    (hc : (A - ∑ j, firstLoss p q A (s j) (d j))^q +
      ∑ j, (assigned p q A (s j) (d j))^q ≤ 1) :
    ∑ j, (residual p q A (s j) (d j))^q ≤ 1-A^q := by
  have h₁ : 0 ≤ ∑ j, firstLoss p q A (s j) (d j) :=
    sum_nonneg fun j _ => sum_nonneg fun i _ => mul_nonneg (hs j i) (hd j i)
  have h₂ := tangent_drop hpq.symm.lt h₁ h₀
  have h₃ := sum_le_sum (s := Finset.univ)
    (fun j _ => column_drop hpq hq ha (hs j) (d j))
  rw [← Finset.mul_sum,Finset.sum_sub_distrib] at h₃
  linarith only [h₂,h₃,hc]

end RareLevels
