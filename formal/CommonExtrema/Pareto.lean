import CommonStates.LayerTail
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Equality in the one-cutoff estimate

An antitone tail bounded by a constant and a quadratic Pareto tail
must coincide everywhere on the positive axis with their minimum
if their areas agree.
-/

open CommonStates MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section

namespace CommonExtrema

def cap (S V t : ℝ) := min S (V / t^2)

theorem cap_integral {S V R : ℝ} (hS : 0 < S) (hR : 0 < R) (he : V = R^2*S) :
    IntegrableOn (cap S V) (Ioi 0) ∧
    (∫ t in Ioi 0, cap S V t) = R*S + V/R := by
  have hl : EqOn (cap S V) (fun _ => S) (Ioc 0 R) := by
    intro t ht
    apply min_eq_left
    rw [le_div_iff₀ (sq_pos_of_pos ht.1), he, mul_comm S]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.1.le ht.2 2) hS.le
  have hu : EqOn (cap S V) (fun t => V * t ^ (-2 : ℝ)) (Ioi R) := by
    intro t ht
    have ht0 := hR.trans (show R < t from ht)
    change min S (V / t^2) = V * t ^ (-2 : ℝ)
    rw [Real.rpow_neg ht0.le, Real.rpow_two, ← div_eq_mul_inv]
    apply min_eq_right
    rw [div_le_iff₀ (sq_pos_of_pos ht0), he, mul_comm S]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hR.le (le_of_lt ht) 2) hS.le
  have hiL : IntegrableOn (cap S V) (Ioc 0 R) :=
    (integrableOn_congr_fun hl measurableSet_Ioc).mpr
      (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
  have hiU : IntegrableOn (cap S V) (Ioi R) :=
    (integrableOn_congr_fun hu measurableSet_Ioi).mpr
      ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) hR).const_mul V)
  rw [← Ioc_union_Ioi_eq_Ioi hR.le, integrableOn_union,
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hiL hiU,
    setIntegral_congr_fun measurableSet_Ioc hl,
    setIntegral_congr_fun measurableSet_Ioi hu, pareto_area hR V,
    setIntegral_const, Real.volume_real_Ioc, sub_zero, max_eq_left hR.le, smul_eq_mul]
  exact ⟨⟨hiL, hiU⟩, rfl⟩

theorem cap_rigidity {S V R : ℝ} {A : ℝ → ℝ}
    (hS : 0 < S) (hR : 0 < R) (he : V = R^2*S)
    (hanti : Antitone A) (hdom : ∀ t > 0, A t ≤ cap S V t)
    (hdemand : R*S + V/R ≤ ∫ t in Ioi 0, A t) :
    ∀ t > 0, A t = cap S V t := by
  have hv : 0 < V := by rw [he]; positivity
  obtain ⟨hc, hci⟩ := cap_integral hS hR he
  have ha : IntegrableOn A (Ioi 0) := by
    by_contra hne
    rw [integral_undef hne] at hdemand
    exact (show 0 < R*S + V/R by positivity).not_ge hdemand
  have hd : A ≤ᵐ[volume.restrict (Ioi 0)] cap S V := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact hdom t ht
  have heq : (∫ t in Ioi 0, A t) = ∫ t in Ioi 0, cap S V t :=
    le_antisymm (integral_mono_ae ha hc hd) (hci.trans_le hdemand)
  have heq0 : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), cap S V t = A t := by
    have hn : 0 ≤ᵐ[volume.restrict (Ioi 0)] (fun t => cap S V t - A t) := by
      filter_upwards [hd] with t ht
      exact sub_nonneg.mpr ht
    have hzero := (integral_eq_zero_iff_of_nonneg_ae hn
      (Integrable.sub hc ha)).mp (by rw [integral_sub hc ha, heq, sub_self])
    filter_upwards [hzero] with t ht
    exact sub_eq_zero.mp ht
  have dense := Measure.dense_of_ae ((ae_restrict_iff' measurableSet_Ioi).mp heq0)
  intro t ht
  refine le_antisymm (hdom t ht) ?_
  by_contra! hlt
  have hs : A t < S := (lt_min_iff.mp hlt).1
  have hstrict : A t * t^2 < V :=
    (lt_div_iff₀ (sq_pos_of_pos ht)).mp (lt_min_iff.mp hlt).2
  let U := {z : ℝ | A t * z^2 < V}
  have ho : IsOpen U := isOpen_lt (continuous_const.mul (continuous_id.pow 2)) continuous_const
  have hne : (Ioi t ∩ U).Nonempty :=
    Filter.nonempty_of_mem (inter_mem (self_mem_nhdsWithin : Ioi t ∈ 𝓝[>] t)
      (mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hstrict)))
  obtain ⟨z, hz, hzU⟩ := dense.exists_mem_open (isOpen_Ioi.inter ho) hne
  have htz : t < z := hzU.1
  have hzz := hz (ht.trans htz)
  have hbig : A t < cap S V z :=
    lt_min hs ((lt_div_iff₀ (sq_pos_of_pos (ht.trans htz))).mpr hzU.2)
  exact (hanti htz.le).not_gt (hbig.trans_eq hzz)

end CommonExtrema
