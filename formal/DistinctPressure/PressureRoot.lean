import DistinctPressure.PressureSelection
import Mathlib.Topology.Order.IntermediateValue

/-! Slope bounds and the unique zero of the pressure. -/

noncomputable section
namespace DistinctPressure.Pressure.System
open Finset Filter
open scoped Topology

variable {α : Type*} [Monoid α] (S : System α)

theorem level_slope {s t : ℝ} (hst : s ≤ t) (n : ℕ) :
    (t-s) * bits S.lo * n ≤ bits (S.Z t n) - bits (S.Z s n) ∧
    bits (S.Z t n) - bits (S.Z s n) ≤ (t-s) * bits S.hi * n := by
  have hscale : S.Z t n = ∑ x ∈ S.maps n, S.scale x ^ s * S.scale x ^ (t - s) := by
    refine sum_congr rfl ?_
    intro x hx
    rw [← Real.rpow_add (S.scale_pos hx), add_sub_cancel]
  have hl : S.Z s n * (S.lo ^ n) ^ (t-s) ≤ S.Z t n := by
    rw [hscale]
    unfold Z part
    rw [Finset.sum_mul]
    refine sum_le_sum ?_
    intro x hx
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (pow_nonneg S.lo_pos.le n) (S.scale_bounds hx).1 (sub_nonneg.mpr hst))
      (Real.rpow_nonneg (S.scale_pos hx).le s)
  have hu : S.Z t n ≤ S.Z s n * (S.hi ^ n) ^ (t-s) := by
    rw [hscale]
    unfold Z part
    rw [Finset.sum_mul]
    refine sum_le_sum ?_
    intro x hx
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (S.scale_pos hx).le (S.scale_bounds hx).2 (sub_nonneg.mpr hst))
      (Real.rpow_nonneg (S.scale_pos hx).le s)
  constructor
  · have h := bits_le (mul_pos (S.Z_pos s n)
      (Real.rpow_pos_of_pos (pow_pos S.lo_pos n) (t-s))) hl
    rw [bits_mul (S.Z_pos s n) (Real.rpow_pos_of_pos (pow_pos S.lo_pos n) _),
      bits_rpow (pow_pos S.lo_pos n), bits_pow] at h
    linarith
  · have h := bits_le (S.Z_pos t n) hu
    rw [bits_mul (S.Z_pos s n) (Real.rpow_pos_of_pos (pow_pos S.hi_pos n) _),
      bits_rpow (pow_pos S.hi_pos n), bits_pow] at h
    linarith

theorem pressure_slope {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    (t-s) * bits S.lo ≤ S.pressure t - S.pressure s ∧
    S.pressure t - S.pressure s ≤ (t-s) * bits S.hi := by
  have h := (S.tendsto_pressure (hs.trans hst)).sub (S.tendsto_pressure hs)
  constructor
  · refine ge_of_tendsto h ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    rw [← sub_div]
    exact (le_div_iff₀ (by positivity : (0 : ℝ) < n)).mpr (S.level_slope hst n).1
  · refine le_of_tendsto h ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    rw [← sub_div]
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < n)).mpr (S.level_slope hst n).2

theorem pressure_strict : StrictAntiOn S.pressure (Set.Ici 0) := by
  intro s hs t _ hst
  exact sub_neg.mp ((S.pressure_slope hs hst.le).2.trans_lt
    (mul_neg_of_pos_of_neg (sub_pos.mpr hst) S.bits_hi_neg))

theorem pressure_continuous : ContinuousOn S.pressure (Set.Ici 0) := by
  have hbound : ∀ x ∈ Set.Ici (0 : ℝ), ∀ y ∈ Set.Ici (0 : ℝ), x ≤ y →
      dist (S.pressure x) (S.pressure y) ≤ (-bits S.lo) * dist x y := by
    intro x hx y hy hxy
    have h := (S.pressure_slope hx hxy).1
    have hm := S.pressure_strict.antitoneOn hx hy hxy
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hm), Real.dist_eq,
      abs_of_nonpos (sub_nonpos.mpr hxy)]
    linarith
  let k : NNReal := ⟨-bits S.lo, neg_nonneg.mpr S.bits_lo_neg.le⟩
  suffices LipschitzOnWith k S.pressure (Set.Ici 0) from this.continuousOn
  refine LipschitzOnWith.of_dist_le_mul ?_
  intro x hx y hy
  rcases le_total x y with h | h
  · exact hbound x hx y hy h
  · rw [dist_comm (S.pressure x), dist_comm x]
    exact hbound y hy x hx h

/-- The nonnegative zero may equal zero for a one-map alphabet. -/
theorem pressure_root : ∃! s : ℝ, 0 ≤ s ∧ S.pressure s = 0 := by
  let c := -bits S.hi
  have hc : 0 < c := neg_pos.mpr S.bits_hi_neg
  let t := S.pressure 0 / c
  have ht : 0 ≤ t := div_nonneg S.pressure_zero_nonneg hc.le
  have hzero : S.pressure t ≤ 0 := by
    have hu := (S.pressure_slope le_rfl ht).2
    rw [sub_zero, show bits S.hi = -c by simp [c]] at hu
    have heq : t * c = S.pressure 0 := div_mul_cancel₀ _ hc.ne'
    linarith
  obtain ⟨s, hs, h⟩ := intermediate_value_Icc' ht
    (S.pressure_continuous.mono Set.Icc_subset_Ici_self)
    (show (0 : ℝ) ∈ Set.Icc (S.pressure t) (S.pressure 0) from
      ⟨hzero, S.pressure_zero_nonneg⟩)
  refine ⟨s, ⟨hs.1, h⟩, ?_⟩
  rintro x ⟨hx, he⟩
  exact S.pressure_strict.injOn hx hs.1 (he.trans h.symm)

theorem pressure_pos_below {s₀ D : ℝ} (hroot : S.pressure s₀ = 0)
    (hD : 0 ≤ D) (hlt : D < s₀) : 0 < S.pressure D := by
  simpa only [hroot] using S.pressure_strict hD (hD.trans hlt.le) hlt

end DistinctPressure.Pressure.System
