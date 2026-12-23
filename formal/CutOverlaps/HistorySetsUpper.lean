import CutOverlaps.HistorySetsStop

/-! Summability in original lengths and a uniform cover
at every small radius in the unscaled Euclidean metric. -/

noncomputable section
open Set Filter Topology RealMultipliers MobiusOverlaps.Cuts
open scoped Classical Pointwise
namespace CutOverlaps.History.Sets
open DistinctPressure.Pressure DistinctPressure.Pressure.Covers
open Metric
open scoped ENNReal NNReal
variable {A : Type*} {f : A → ℂ → ℂ} {Ω K : Set ℂ} {o x y : ℂ} {n m : ℕ}
    {a b : Function.End Ω}


variable [Fintype A] [Nonempty A] {F : OpenFamily Ω f} {s t : ℝ}

namespace Core
variable (c : Core F K)
include c

theorem series (hs : 0 ≤ s) (zero : pressure K F s = 0) (ht : s < t) :
    Summable (Z K F t) := by
  have neg : pressure K F t < 0 := (c.strict hs (hs.trans ht.le) ht).trans_eq zero
  have mid : pressure K F t / 2 < 0 := by linarith
  have low := (c.limit (hs.trans ht.le)).eventually_lt_const (show pressure K F t < pressure K F t / 2 by linarith)
  have q := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) mid
  apply (summable_geometric_of_lt_one (by positivity) q).of_norm_bounded_eventually
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [low,eventually_gt_atTop 0] with n hn pos
  rw [Real.norm_of_nonneg (c.Z_pos t n).le]
  apply (bits_le_iff (c.Z_pos t n) (by positivity)).mp
  rw [bits_pow,bits_two_rpow,mul_comm]
  exact ((div_lt_iff₀ (by positivity : (0:ℝ) < n)).mp hn).le

theorem uniform (hs : 0 ≤ s) (zero : pressure K F s = 0) (ht : s < t) :
    Uniform K t := by
  obtain ⟨q⟩ := c.control
  obtain ⟨m,⟨h⟩,large⟩ := (c.blocks.and (eventually_ge_atTop q.N)).exists
  have summable := h.S.Z_summable_above hs ((h.zero_iff c hs).mpr zero) ht
  have pos := one_pos.trans_le q.wide
  refine ⟨(h.S.letters.card * ∑' n, h.S.Z t n)*q.radius^t,?_⟩
  intro r hr small
  obtain ⟨N,hN⟩ := h.S.depth_exists (div_pos hr pos)
  refine ⟨_,h.centers c q large small hN,?_⟩
  have cost := h.S.stopped_cost (hs.trans ht.le) (div_pos hr pos).le summable N
  refine le_trans ?_ (mul_le_mul_of_nonneg_right cost (Real.rpow_nonneg pos.le t))
  rw [mul_assoc,←Real.mul_rpow (div_pos hr pos).le pos.le,div_mul_cancel₀ _ pos.ne']

theorem upper (hs : 0 ≤ s) (zero : pressure K F s = 0) :
    upperBox K ≤ ENNReal.ofReal s := by
  have tend := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add s
  rw [add_zero] at tend
  refine ge_of_tendsto (ENNReal.tendsto_ofReal tend) ?_
  filter_upwards with n
  have h : s < s + 1 / ((n:ℝ)+1) := lt_add_of_pos_right _ (by positivity)
  exact upper_le K (hs.trans h.le) (c.uniform hs zero h)

end Core

end CutOverlaps.History.Sets
