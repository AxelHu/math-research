import PeakFlat.IntegerPhaseTails

/-! On a block of ticks, all peaks to one side have a joint phase
error bounded by a product of two geometric tails, not by the number
of ticks or by the number of selected centers. -/
noncomputable section
namespace PeakFlat.CrossBlockPhaseTails
open Finset PeakFlat.IntegerPhaseTails

private theorem natAbs_of_ordered_sum (i a j : ℤ) (hi : i≤a) (hj : a≤j) :
    (j-i).natAbs=(j-a).natAbs+(a-i).natAbs := by
  apply Int.ofNat_inj.mp
  rw [Int.natCast_add,Int.natCast_natAbs,Int.natCast_natAbs,Int.natCast_natAbs,
    abs_of_nonneg (by omega : 0 ≤ j-i),abs_of_nonneg (by omega : 0 ≤ j-a),
    abs_of_nonneg (by omega : 0 ≤ a-i)]
  omega

theorem left_cross_tail (ticks peaks : Finset ℤ) (q : ℝ) (hq : 0≤q) (hq₁ : q<1)
    (a : ℤ) (L : ℕ) (hTicks : ∀ n∈ticks,a≤n) (hPeaks : ∀ j∈peaks,j≤a)
    (hGap : ∀ j∈peaks,L≤(j-a).natAbs) :
    ∑ n∈ticks,∑ j∈peaks,q^(n-j).natAbs ≤ (2/(1-q))*(2*(q^L/(1-q))) := by
  have E : (∑ n∈ticks,∑ j∈peaks,q^(n-j).natAbs)
    = (∑ n∈ticks,q^(n-a).natAbs)*(∑ j∈peaks,q^(a-j).natAbs) := by
    rw [sum_mul]
    refine sum_congr rfl (fun n hn=>?_)
    rw [mul_sum]
    exact sum_congr rfl (fun j hj=>by rw [natAbs_of_ordered_sum j a n (hPeaks _ hj) (hTicks _ hn),pow_add])
  rw [E]
  have HT := two_sided_geometric_tail ticks q hq hq₁ a 0 (fun _ _=>zero_le _)
  rw [pow_zero,←mul_div_assoc,mul_one] at HT
  have HP := two_sided_geometric_tail peaks q hq hq₁ a L hGap
  have Hn (j : ℤ) : (a-j).natAbs=(j-a).natAbs := by rw [←Int.natAbs_neg,neg_sub]
  simp_rw [Hn]
  exact mul_le_mul HT HP (sum_nonneg fun _ _=>pow_nonneg hq _) (div_nonneg (by norm_num) (sub_nonneg.mpr hq₁.le))

theorem right_cross_tail (ticks peaks : Finset ℤ) (q : ℝ) (hq : 0≤q) (hq₁ : q<1)
    (a : ℤ) (L : ℕ) (hTicks : ∀ n∈ticks,n≤a) (hPeaks : ∀ j∈peaks,a≤j)
    (hGap : ∀ j∈peaks,L≤(j-a).natAbs) :
    ∑ n∈ticks,∑ j∈peaks,q^(n-j).natAbs ≤ (2/(1-q))*(2*(q^L/(1-q))) := by
  have Hn (i j : ℤ) : (i-j).natAbs=(j-i).natAbs := by rw [←Int.natAbs_neg,neg_sub]
  have E : (∑ n∈ticks,∑ j∈peaks,q^(n-j).natAbs)
    = (∑ n∈ticks,q^(n-a).natAbs)*(∑ j∈peaks,q^(j-a).natAbs) := by
    rw [sum_mul]
    refine sum_congr rfl (fun n hn=>?_)
    rw [mul_sum]
    refine sum_congr rfl (fun j hj=>?_ )
    rw [Hn n j,natAbs_of_ordered_sum n a j (hTicks _ hn) (hPeaks _ hj),Hn n a,pow_add,mul_comm]
  rw [E]
  have HT := two_sided_geometric_tail ticks q hq hq₁ a 0 (fun _ _=>zero_le _)
  rw [pow_zero,←mul_div_assoc,mul_one] at HT
  exact mul_le_mul HT (two_sided_geometric_tail peaks q hq hq₁ a L hGap)
    (sum_nonneg fun _ _=>pow_nonneg hq _) (div_nonneg (by norm_num) (sub_nonneg.mpr hq₁.le))

#print axioms left_cross_tail
#print axioms right_cross_tail
end PeakFlat.CrossBlockPhaseTails
