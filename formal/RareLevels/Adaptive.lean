import RareLevels.Delete

/-!
The alternative deduction valid for every order q > 1. Keep
(d - (q A^(q-1) s d)^(1/q))_+ and assign exactly those groups
with positive retention. The sum over the whole column is essential.
-/

noncomputable section
namespace RareLevels
open Finset

variable {p q A : ℝ} {I J : Type*} [Fintype I] [Fintype J]

def deduction (q A s d : ℝ) := (q*A^(q-1)*(s*d))^(1/q)
def keep (q A s d : ℝ) := max (d-deduction q A s d) 0
def retained (u x : ℝ) := max (x-x^u) 0
def active (q A : ℝ) (s d : I → ℝ) :=
  univ.filter fun i => deduction q A (s i) (d i) < d i

theorem keep_scaled (hpq : p.HolderConjugate q) (ha : 0 ≤ A)
    {s x : ℝ} (hs : 0 ≤ s) (hx : 0 ≤ x) :
    keep q A s (cap p q A s*x) = cap p q A s*retained (1/q) x := by
  let L := cap p q A s
  have hl : 0 ≤ L := mul_nonneg ha (Real.rpow_nonneg (mul_nonneg hpq.symm.pos.le hs) _)
  have he : q*A^(q-1)*(s*(L*x)) = L^q*x := by
    rw [split_power hl hpq.symm.pos,show L^(q-1)=q*A^(q-1)*s from cap_power hpq ha hs]
    ring
  have h : deduction q A s (L*x) = L*x^(1/q) := by
    rw [deduction,he,Real.mul_rpow (Real.rpow_nonneg hl _) hx,
      one_div,Real.rpow_rpow_inv hl hpq.symm.pos.ne']
  change keep q A s (L*x) = L*retained (1/q) x
  rw [keep,h,retained,mul_max_of_nonneg _ _ hl,mul_zero,mul_sub]

theorem adaptive_column (hq : 1 < q) (ha : 0 ≤ A)
    {s d : I → ℝ} (hs : ∀ i, 0 ≤ s i) (hd : ∀ i, 0 ≤ d i) :
    q*A^(q-1) * (∑ i ∈ active q A s d, s i * d i) ≤
      (∑ i ∈ active q A s d, d i)^q - (∑ i, keep q A (s i) (d i))^q := by
  let S := active q A s d
  let L (i : I) := deduction q A (s i) (d i)
  have hq' := zero_lt_one.trans hq
  have h₀ (i : I) : 0 ≤ q*A^(q-1)*(s i*d i) :=
    mul_nonneg (mul_nonneg hq'.le (Real.rpow_nonneg ha _)) (mul_nonneg (hs i) (hd i))
  have hL (i : I) : 0 ≤ L i := Real.rpow_nonneg (h₀ i) _
  have h₁ (i : I) : L i ^ q = q*A^(q-1)*(s i*d i) := by
    unfold L deduction
    rw [one_div,Real.rpow_inv_rpow (h₀ i) hq'.ne']
  have h₂ (i : I) (hi : i ∈ S) : L i ≤ d i := (mem_filter.mp hi).2.le
  have h₃ : ∑ i, keep q A (s i) (d i) = ∑ i ∈ S, (d i-L i) := by
    unfold S active
    rw [Finset.sum_filter]
    refine sum_congr rfl fun i _ => ?_
    split
    · rename_i h
      exact max_eq_left (sub_nonneg.mpr h.le)
    · rename_i h
      exact max_eq_right (sub_nonpos.mpr (le_of_not_gt h))
  rw [h₃]
  have hy := sum_nonneg (s := S) fun i hi => sub_nonneg.mpr (h₂ i hi)
  have hy' : ∑ i ∈ S, (d i-L i) ≤ ∑ i ∈ S, d i :=
    sum_le_sum fun i _ => sub_le_self _ (hL i)
  apply le_trans _ (cost_drop hq hy hy')
  rw [sum_sub_distrib,sub_sub_cancel,Finset.sum_mul,Finset.mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [← h₁ i,split_power (hL i) hq']
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hL i)
    ((h₂ i hi).trans (single_le_sum (fun j _ => hd j) hi)) (sub_nonneg.mpr hq.le)) (hL i)

theorem adaptive_deletion (hq : 1 < q) (ha : 0 ≤ A)
    {s d : J → I → ℝ} (hs : ∀ j i, 0 ≤ s j i) (hd : ∀ j i, 0 ≤ d j i)
    (h₀ : (∑ j, ∑ i ∈ active q A (s j) (d j), s j i*d j i) ≤ A)
    (hc : (A - ∑ j, ∑ i ∈ active q A (s j) (d j), s j i*d j i)^q +
      ∑ j, (∑ i ∈ active q A (s j) (d j), d j i)^q ≤ 1) :
    ∑ j, (∑ i, keep q A (s j i) (d j i))^q ≤ 1-A^q := by
  have h₁ : 0 ≤ ∑ j, ∑ i ∈ active q A (s j) (d j), s j i*d j i :=
    sum_nonneg fun j _ => sum_nonneg fun i _ => mul_nonneg (hs j i) (hd j i)
  have h₂ := tangent_drop hq h₁ h₀
  have h₃ := sum_le_sum (s := univ) fun j _ => adaptive_column hq ha (hs j) (hd j)
  rw [← Finset.mul_sum,sum_sub_distrib] at h₃
  linarith only [hc,h₂,h₃]

end RareLevels
