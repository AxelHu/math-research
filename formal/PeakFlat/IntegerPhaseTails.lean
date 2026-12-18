import PeakFlat.Block
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! Uniformly bound omitted phases, both along a path and across peak
centers, by the two tails of a geometric series. -/
noncomputable section
namespace PeakFlat.IntegerPhaseTails
open Finset
open scoped BigOperators

private theorem finite_geom_shift_le (s : Finset ℕ) (q : ℝ) (hq : 0≤q) (hq₁ : q<1)
    (L : ℕ) (hs : ∀ n∈s,L≤n) :
    ∑ n∈s,q^n≤q^L/(1-q) := by
  classical
  let t := s.image (fun n=>n-L)
  have hinj : Set.InjOn (fun n : ℕ=>n-L) (↑s : Set ℕ) := by
    intro i hi j hj hij
    have hi' := hs i hi
    have hj' := hs j hj
    change i-L=j-L at hij
    omega
  have Hsum : (∑ n∈s,q^n) = q^L*(∑ n∈t,q^n) := by
    rw [mul_sum,show (∑ n∈t,q^L*q^n)=∑ n∈s,q^L*q^(n-L) from sum_image hinj]
    exact sum_congr rfl fun n hn=>by rw [←pow_add,Nat.add_comm,Nat.sub_add_cancel (hs _ hn)]
  rw [Hsum,div_eq_mul_inv]
  have H := (summable_geometric_of_lt_one hq hq₁).sum_le_tsum t (fun i _=>pow_nonneg hq i)
  rw [tsum_geometric_of_lt_one hq hq₁] at H
  exact mul_le_mul_of_nonneg_left H (pow_nonneg hq _)

theorem two_sided_geometric_tail (s : Finset ℤ) (q : ℝ) (hq : 0≤q) (hq₁ : q<1)
    (c : ℤ) (L : ℕ) (hs : ∀ n∈s,L≤(n-c).natAbs) :
    ∑ n∈s,q^(n-c).natAbs ≤ 2*(q^L/(1-q)) := by
  classical
  let p := s.filter (c≤·)
  let m := s.filter (fun n=>¬ c≤n)
  have hDis : Disjoint p m := by
    apply disjoint_left.mpr
    intro x hx hy
    exact (mem_filter.mp hy).2 (mem_filter.mp hx).2
  have hBoth : p∪m=s := by
    ext n
    by_cases h : c≤n
    · simp [p,m,h]
    · simp [p,m,h,lt_of_not_ge h]
  have hP : Set.InjOn (fun n : ℤ=>(n-c).natAbs) (↑p : Set ℤ) := by
    intro i hi j hj h
    have hi' := (mem_filter.mp hi).2
    have hj' := (mem_filter.mp hj).2
    change (i-c).natAbs=(j-c).natAbs at h
    have H := congrArg (fun k : ℕ=>(k:ℤ)) h
    change ((i-c).natAbs:ℤ)=((j-c).natAbs:ℤ) at H
    rw [Int.natCast_natAbs,Int.natCast_natAbs,
      abs_of_nonneg (by omega : 0 ≤ i-c),
      abs_of_nonneg (by omega : 0 ≤ j-c)] at H
    omega
  have hM : Set.InjOn (fun n : ℤ=>(n-c).natAbs) (↑m : Set ℤ) := by
    intro i hi j hj h
    have hi' := (mem_filter.mp hi).2
    have hj' := (mem_filter.mp hj).2
    change (i-c).natAbs=(j-c).natAbs at h
    have H := congrArg (fun k : ℕ=>(k:ℤ)) h
    change ((i-c).natAbs:ℤ)=((j-c).natAbs:ℤ) at H
    rw [Int.natCast_natAbs,Int.natCast_natAbs,
      abs_of_nonpos (by omega : i-c≤0),
      abs_of_nonpos (by omega : j-c≤0)] at H
    omega
  have H (s' : Finset ℤ) (hs' : s'⊆s) (hinj : Set.InjOn
      (fun n : ℤ=>(n-c).natAbs) (↑s' : Set ℤ)) :
      ∑ n∈s',q^(n-c).natAbs≤q^L/(1-q) := by
    rw [←sum_image hinj]
    apply finite_geom_shift_le _ q hq hq₁ L
    intro n hn
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hn
    exact hs m (hs' hm)
  rw [←hBoth,sum_union hDis,two_mul]
  exact add_le_add (H p (filter_subset _ _) hP) (H m (filter_subset _ _) hM)

theorem omitted_phase_product_error (s : Finset ℤ) (q : ℝ) (hq : 0≤q) (hq₁ : q<1)
    (c : ℤ) (L : ℕ) (a : ℤ→ℂ) (C : ℝ) (hC : 0≤C)
    (ha : ∀ j,‖a j‖≤1) (hError : ∀ j,‖a j-1‖≤C*q^(j-c).natAbs)
    (hs : ∀ j∈s,L≤(j-c).natAbs) :
    ‖(∏ j∈s,a j)-1‖≤2*C*q^L/(1-q) := by
  have H := PeakFlat.phases s a (fun _=>1) ha (fun _=>by simp)
  simp only [prod_const_one] at H
  refine H.trans ((sum_le_sum (fun i _=>hError i)).trans ?_)
  rw [←mul_sum]
  apply (mul_le_mul_of_nonneg_left (two_sided_geometric_tail s q hq hq₁ c L hs) hC).trans
  ring_nf
  exact le_rfl

#print axioms omitted_phase_product_error
end PeakFlat.IntegerPhaseTails
