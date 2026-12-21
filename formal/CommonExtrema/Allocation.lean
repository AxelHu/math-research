import CommonExtrema.Lower
import CommonExtrema.Pareto

/-!
# The exact distribution allocated to each matching state

Equality forces every prefix of nonroot rectangles to use exactly
its available positive tail, including at all endpoints. No density
regularity on the underlying probability space is assumed.
-/

open MeasureTheory CommonStates Set Filter
open scoped ENNReal
noncomputable section

namespace CommonExtrema

universe u v
variable {Ω : Type u} {S : Type v} [MeasurableSpace Ω] [MeasurableSpace S]
variable {e : Experiment Ω S} {n : ℕ} [MeasurableSingletonClass S]

namespace Listing

variable (L : Listing e n) (d : Density e)

def tail (k : ℕ) (t : ℝ) : ℝ :=
  (e.q.restrict (L.cells k)).real {x | t < d.h x - 1}

theorem prefix_area_eq (hn : 0 < n) (hpos : ∀ a, 0 < e.mass a)
    (ht : d.CenteredTail (critical n)) {k : ℕ} (hk : k ≤ n) :
    total L.y k - area L.y k = rate n * Real.sqrt (area L.y k) := by
  have h := (L.equality_profile d hn hpos ht).1
  have ha : total L.y k = total (criticalMass n) k :=
    Finset.sum_congr rfl fun i hi => h i (lt_of_lt_of_le (Finset.mem_range.mp hi) hk)
  have hb : area L.y k = area (criticalMass n) k :=
    Finset.sum_congr rfl fun i hi =>
      congrArg (fun x : ℝ => x^2) (h i (lt_of_lt_of_le (Finset.mem_range.mp hi) hk))
  rw [ha,hb,criticalMass,prefix_balance (rate_spec hn).1,← height_eq]

theorem exact_prefix_tail (hn : 0 < n) (hpos : ∀ a, 0 < e.mass a)
    (ht : d.CenteredTail (critical n)) {k : ℕ} (hk : k ≤ n)
    (t : ℝ) (ht0 : 0 < t) :
    L.tail d k t = cap (area L.y k) (critical n) t := by
  have hk' : k ≤ n+1 := hk.trans (Nat.le_succ _)
  have hV : 0 < critical n := by
    have hr : 0 < rate n := by linarith [(rate_spec hn).1.1]
    unfold critical
    positivity
  let μ := e.q.restrict (L.cells k)
  have hμ : μ.real univ = area L.y k := by
    rw [show μ = e.q.restrict (L.cells k) from rfl,
      measureReal_restrict_apply_univ, L.q_cells hk']
  have hd : ∀ x > 0, L.tail d k x ≤ cap (area L.y k) (critical n) x := by
    intro x hx
    apply le_min
    · rw [← hμ]
      exact measureReal_mono (subset_univ _)
    · have hu : L.tail d k x ≤ e.q.real {y | x < d.h y - 1} :=
        ENNReal.toReal_mono (measure_ne_top _ _) (Measure.restrict_le_self _)
      apply hu.trans
      apply le_trans (measureReal_mono (show {y | x < d.h y - 1} ⊆
        {y | x < |d.h y - 1|} from fun y hy =>
        (show x < d.h y - 1 from hy).trans_le (le_abs_self _)))
      exact (le_div_iff₀ (sq_pos_of_pos hx)).mpr ((mul_comm _ _).trans_le (ht x hx))
  by_cases hk0 : k = 0
  · exact le_antisymm (hd _ ht0) (by
      rw [hk0, area_zero, cap, min_eq_left (by positivity)]
      exact measureReal_nonneg)
  have hS : 0 < area L.y k :=
    lt_of_lt_of_le (sq_pos_of_pos (show 0 < L.y 0 from hpos _))
      (Finset.single_le_sum (f := fun i => (L.y i)^2) (fun _ _ => sq_nonneg _)
        (Finset.mem_range.mpr (Nat.pos_of_ne_zero hk0)))
  let H := Real.sqrt (area L.y k)
  have hH : 0 < H := Real.sqrt_pos.mpr hS
  have hH2 : H^2 = area L.y k := Real.sq_sqrt hS.le
  let R := rate n / (2*H)
  have hr : 0 < rate n := by linarith [(rate_spec hn).1.1]
  have hR : 0 < R := by unfold R; positivity
  have he : critical n = R^2 * area L.y k := by
    rw [← hH2, critical]
    unfold R
    field_simp
    norm_num
  have hanti : Antitone (L.tail d k) :=
    fun _ _ h => measureReal_mono (fun _ hx => lt_of_le_of_lt h hx)
  apply cap_rigidity hS hR he hanti hd _ t ht0
  let f : Ω → ℝ := fun x => max (d.h x - 1) 0
  have hi : Integrable d.h μ := d.integrable.integrableOn
  have hf : Integrable f μ := (hi.sub (integrable_const _)).pos_part
  calc
    _ = rate n * H := by rw [← hH2, critical]; unfold R; field_simp; ring
    _ = total L.y k - area L.y k := (L.prefix_area_eq d hn hpos ht hk).symm
    _ = ∫ x, d.h x - 1 ∂μ := by
      rw [integral_sub hi (integrable_const _), integral_const, hμ, smul_eq_mul, mul_one]
      exact congrArg (fun z : ℝ => z - area L.y k)
        ((d.represent _ (L.cells_measurable k)).trans (L.p_cells hk')).symm
    _ ≤ ∫ x, f x ∂μ :=
      integral_mono (hi.sub (integrable_const _)) hf (fun _ => le_max_left _ _)
    _ = ∫ x in Ioi 0, L.tail d k x := by
      rw [hf.integral_eq_integral_meas_lt (Eventually.of_forall fun _ => le_max_right _ _)]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro v hv
      change μ.real {x | v < max (d.h x - 1) 0} = μ.real {x | v < d.h x - 1}
      change 0 < v at hv
      simp only [lt_max_iff, not_lt.mpr hv.le, or_false]

omit [MeasurableSingletonClass S] in
theorem cells_succ (k : ℕ) : L.cells (k+1) = L.cells k ∪ e.cell (L.state k) := by
  unfold cells
  rw [Finset.range_add_one, Finset.set_biUnion_insert, union_comm]

theorem exact_cell_tail (hn : 0 < n) (hpos : ∀ a, 0 < e.mass a)
    (ht : d.CenteredTail (critical n)) {k : ℕ} (hk : k < n)
    (t : ℝ) (ht0 : 0 < t) :
    (e.q.restrict (e.cell (L.state k))).real {x | t < d.h x - 1} =
      cap (area L.y (k+1)) (critical n) t - cap (area L.y k) (critical n) t := by
  let A := {x | t < d.h x - 1}
  have hd : Disjoint (L.cells k) (e.cell (L.state k)) := by
    apply disjoint_left.mpr
    intro x hx hx'
    obtain ⟨i, hi, hi'⟩ := mem_iUnion₂.mp hx
    have hik := Finset.mem_range.mp hi
    have he := L.inj i (hik.trans (hk.trans (Nat.lt_succ_self _))) k
      (hk.trans (Nat.lt_succ_self _)) ((e.mem_cell.mp hi').1.symm.trans (e.mem_cell.mp hx').1)
    exact hik.ne he
  rw [← L.exact_prefix_tail d hn hpos ht (Nat.succ_le_of_lt hk) t ht0,
    ← L.exact_prefix_tail d hn hpos ht hk.le t ht0]
  unfold tail
  have hde : Disjoint (A ∩ L.cells k) (A ∩ e.cell (L.state k)) :=
    hd.mono inter_subset_right inter_subset_right
  have hma : NullMeasurableSet A e.q :=
    nullMeasurableSet_lt aemeasurable_const
      (d.integrable.aemeasurable.sub aemeasurable_const)
  rw [measureReal_restrict_apply' (L.cells_measurable (k+1)),
    measureReal_restrict_apply' (L.cells_measurable k),
    measureReal_restrict_apply' (e.measurable_cell _), L.cells_succ k, inter_union_distrib_left,
    measureReal_union₀ ((hma.inter (e.measurable_cell _).nullMeasurableSet)) hde.aedisjoint,
    add_sub_cancel_left]

end Listing

end CommonExtrema
