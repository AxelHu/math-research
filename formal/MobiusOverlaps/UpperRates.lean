import MobiusOverlaps.CellLaws
import MobiusOverlaps.RootGap

/-! Upper rates from arbitrary cell laws. These estimates include
the upper low-order dimension whenever the cell masses come from
a probability measure on the compact invariant set. -/

noncomputable section
open Real Filter Topology
namespace MobiusOverlaps.Example

def upperRate (A : ℕ → ℝ) := limsup (fun k : ℕ => A k / (k * log 2)) atTop

theorem rate_bound {A : ℕ → ℝ} (h : ∀ k, 0 ≤ A k ∧ A k ≤ ceilingCost k) :
    upperRate A ≤ log 2 / log 9 := by
  have l : Tendsto (fun k : ℕ => (log 10 / log 2) / k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have u := l.add_const (exponent:ℝ)
  rw [zero_add] at u
  have a : (fun k : ℕ => A k / (k * log 2)) ≤ᶠ[atTop]
      fun k : ℕ => (log 10/log 2)/k + (exponent:ℝ) := by
    filter_upwards [eventually_gt_atTop 0] with k hk
    have p := log_two_pos
    refine (div_le_div_of_nonneg_right (h k).2 (by positivity : 0 ≤ (k:ℝ)*log 2)).trans_eq ?_
    unfold ceilingCost
    field_simp
  have b : ∀ k : ℕ, 0 ≤ A k / (k * log 2) := fun k =>
    div_nonneg (h k).1 (mul_nonneg (Nat.cast_nonneg _) log_two_pos.le)
  exact (limsup_le_limsup a (isCoboundedUnder_le_of_le _ b) u.isBoundedUnder_le).trans_eq
    u.limsup_eq

theorem shannon_upper (P : ∀ k, CellLaw k) :
    upperRate (fun k => (P k).shannon) ≤ log 2 / log 9 := by
  refine rate_bound fun k => ⟨?_,(P k).shannon_bound⟩
  have h := (Small.info_refine (P k).ne (P k).pos (P k).support_bound).1
  rw [(P k).total,Small.info,log_one,mul_zero,neg_zero] at h
  exact h

theorem renyi_upper (P : ∀ k, CellLaw k) {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    upperRate (fun k => (P k).renyi r) ≤ log 2 / log 9 := by
  refine rate_bound fun k => ⟨?_,(P k).renyi_bound hr hr'⟩
  have h := (Small.power_refine (P k).ne (P k).pos (P k).support_bound hr hr'.le).1
  rw [(P k).total,one_rpow] at h
  exact div_nonneg (log_nonneg h) (sub_pos.mpr hr').le

theorem true_vs_full (P : ∀ k, CellLaw k) {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    ∃ s t, UniqueRoot (intrinsicSum r) s ∧ UniqueRoot (fullSum r) t ∧
      s < min 1 t ∧ upperRate (fun k => (P k).renyi r) < min 1 t := by
  obtain ⟨s,t,hs,ht,lo,mid,hi⟩ := weighted_gap hr'
  have gap := mid.trans_le (le_min full_estimate_below_one.le hi)
  exact ⟨s,t,hs,ht,lo.trans_lt gap,(renyi_upper P hr hr').trans_lt gap⟩

end MobiusOverlaps.Example
