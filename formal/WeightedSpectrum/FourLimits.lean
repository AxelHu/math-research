import WeightedSpectrum.FourConvergence
import WeightedSpectrum.FourPressure

/-! The capped map scores tend to their infimum over every length.
Together with spatial convergence, this gives a strict gap between two
genuine limits in the explicit four-letter example. -/

noncomputable section
namespace WeightedSpectrum.Four
open MeasureTheory Filter Finset
open scoped Topology
open Affine (shannon duration divergence score gridEntropy streamLaw)

namespace System
variable (S : System) (p : Law)

theorem strong_nonneg {n : ℕ} (hn : 0 < n) : 0 ≤ S.strong p n := by
  let T := S.products n
  let u := S.reference p n
  have h0 : ∀ g, 0 ≤ u g := S.reference_nonneg p n
  have ht : ∑ g ∈ T, u g = 1 := S.reference_total p n
  have hh : 0 ≤ shannon T u := by
    refine neg_nonneg.mpr (sum_nonpos fun g hg => ?_)
    have h1 : u g ≤ 1 := (single_le_sum (f:=u) (fun x _ => h0 x) hg).trans_eq ht
    exact mul_nonpos_of_nonneg_of_nonpos (h0 g) (Real.log_nonpos (h0 g) h1)
  have hd : 0 < duration T u := by
    refine sum_pos (fun g hg => ?_) (S.products_nonempty n)
    obtain ⟨hl,hr⟩ := S.product_contraction hn hg
    exact mul_pos (S.reference_pos p hg) (neg_pos.mpr (Real.log_neg hl hr))
  refine le_trans ?_ ((S.strong_maximum p hn).2 (S.to_values p h0 ht))
  change 0 ≤ score T u u
  rw [score, show divergence T u u = 0 by simp [divergence], mul_zero, zero_div, sub_zero]
  exact le_min zero_le_one (div_nonneg hh hd.le)

theorem testSum_repeat (s : ℝ) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1)
    (n r k : ℕ) :
    S.testSum p (n*k+r) s x ≤ (S.testSum p n s x)^k * S.testSum p r s x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, add_comm (n*k) n, add_assoc, pow_succ', mul_assoc]
    exact (S.testSum_product p s hx n _).trans
      (mul_le_mul_of_nonneg_left ih (S.testSum_pos p n s x).le)

theorem testSum_eventually {n : ℕ} (hn : 0 < n) {s x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1)
    (h : S.testSum p n s x < 1) :
    ∀ᶠ m : ℕ in atTop, S.testSum p m s x < 1 := by
  refine Eventually.atTop_of_arithmetic hn.ne' fun r _ => ?_
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (S.testSum_pos p n s x).le h).mul_const (S.testSum p r s x)
  rw [zero_mul] at ht
  exact (ht.eventually (gt_mem_nhds zero_lt_one)).mono
    (fun k hk => (S.testSum_repeat p s hx n r k).trans_lt hk)

theorem strong_converges :
    Tendsto (S.strong p) atTop (𝓝 (sInf (S.strong p '' Set.Ioi 0))) := by
  have hb : BddBelow (S.strong p '' Set.Ioi 0) := by
    refine ⟨0,?_⟩
    rintro _ ⟨n,hn,rfl⟩
    exact S.strong_nonneg p hn
  have hne : (S.strong p '' Set.Ioi 0).Nonempty := ⟨_,1,Nat.zero_lt_one,rfl⟩
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro a ha
    filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
    exact ha.trans_le (csInf_le hb ⟨m,hm,rfl⟩)
  · intro b hb'
    obtain ⟨_,⟨n,hn,rfl⟩,hlt⟩ := exists_lt_of_csInf_lt hne hb'
    obtain ⟨x,hx,h⟩ := (S.strict_test p hn).mp hlt
    filter_upwards [eventually_gt_atTop (0:ℕ), S.testSum_eventually p hn hx h] with m hm hsum
    exact (S.strict_test p hm).mpr ⟨x,hx,hsum⟩

end System

namespace Example

theorem two_limits :
    ∃ D B : ℝ,
      Tendsto (fun t : ℕ => gridEntropy (streamLaw (System.symbolLaw law)) model.code t / t)
        atTop (𝓝 D) ∧
      Tendsto (model.strong law) atTop (𝓝 B) ∧
      B = sInf (model.strong law '' Set.Ioi 0) ∧
      D ≤ 7/8 ∧ 7/8 + 1/2^24 < B ∧ D + 1/2^24 < B := by
  obtain ⟨D,hD,hd,hgap⟩ := spatial_limit
  exact ⟨D,_,hD,model.strong_converges law,rfl,hd,
    barrier_lt.trans_le infimum_bound,hgap⟩

end Example
end WeightedSpectrum.Four
