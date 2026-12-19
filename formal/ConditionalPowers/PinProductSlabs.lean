import ConditionalPowers.PinSlabRecurrence
import ConditionalPowers.PinCoordinate
import ConditionalPowers.PinRefresh

/-! Combining pin sources with different alphabets, contractions,
ambient dimensions and probability weights. -/
noncomputable section
namespace ConditionalPowers.PinSlab
open MeasureTheory Set Function
open scoped ENNReal

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X]

def HasSlabs (ν : Measure X) : Prop :=
  ∃ S α : ℝ, 0 < S ∧ 0 < α ∧ ∀ L : X →L[ℝ] ℝ, ‖L‖ = 1 →
    ∀ c r : ℝ, 0 < r → r ≤ 1 → ν {x | |L x-c| ≤ r} ≤ ENNReal.ofReal (S*r^α)

omit [MeasurableSpace X] in
theorem normalize {L : X →L[ℝ] ℝ} {r t : ℝ} (ht : 0 < t) (hL : t ≤ ‖L‖)
    (hr : 0 < r) (c : ℝ) : ∃ P : X →L[ℝ] ℝ, ‖P‖ = 1 ∧
      ∃ b : ℝ, slab L c r ⊆ slab P b (r/t) := by
  have hp := ht.trans_le hL
  refine ⟨‖L‖⁻¹ • L,(norm_smul_of_nonneg (inv_nonneg.mpr hp.le) _).trans
    (inv_mul_cancel₀ hp.ne'), ‖L‖⁻¹*c, ?_⟩
  intro x hx
  change |‖L‖⁻¹*L x - ‖L‖⁻¹*c| ≤ r/t
  rw [← mul_sub,abs_mul,abs_of_pos (inv_pos.mpr hp),inv_mul_eq_div]
  exact (div_le_div_of_nonneg_right (show |L x-c| ≤ r from hx) hp.le).trans
    (div_le_div_of_nonneg_left hr.le ht hL)

variable {I : Type*} [Fintype I] [DecidableEq I] {T : I → Type*}
    [∀ i, NormedAddCommGroup (T i)] [∀ i, NormedSpace ℝ (T i)]
    [∀ i, FiniteDimensional ℝ (T i)] [∀ i, MeasurableSpace (T i)]
    [∀ i, BorelSpace (T i)] [∀ i, SecondCountableTopology (T i)]

/-- Products of independent scalar-slab laws retain a common power
bound, with no requirement that the factors have the same exponent. -/
theorem independent (ν : ∀ i, Measure (T i)) [∀ i, IsProbabilityMeasure (ν i)]
    (h : ∀ i, HasSlabs (ν i)) : HasSlabs (Measure.pi ν) := by
  classical
  unfold HasSlabs at h ⊢
  choose S α hS hα hh using h
  obtain ⟨a,ha,_,ha'⟩ := positive_min α
  obtain ⟨t,ht,_,hkey⟩ := key_coordinate T
  let D := max 1 (∑ i, S i)
  have hD : 1 ≤ D := le_max_left _ _
  have hd : 0 < D := one_pos.trans_le hD
  refine ⟨D / t^a,a,by positivity,ha,?_⟩
  intro L hL c r hr _
  rw [div_mul_eq_mul_div, mul_div_assoc, ← Real.div_rpow hr.le ht.le]
  by_cases hrt : r ≤ t
  · obtain ⟨i,hi⟩ := hkey L hL
    have hm : MeasurableSet {x | |L x - c| ≤ r} :=
      measurableSet_le (L.continuous.sub continuous_const).abs.measurable measurable_const
    apply sections ν i hm
    intro x
    obtain ⟨P,hP,b,hsub⟩ := normalize ht hi hr (c-L (update x i 0))
    have hsub' : {y | |L (update x i y) - c| ≤ r} ⊆ slab P b (r/t) := by
      apply Set.Subset.trans _ hsub
      intro y hy
      change |L (update x i y)-c| ≤ r at hy
      rw [update_row] at hy
      change |L.comp (ContinuousLinearMap.single ℝ T i) y - (c-L (update x i 0))| ≤ r
      rw [show ∀ u v : ℝ, u - (c-v) = v+u-c by intros; ring]
      exact hy
    have hr' := (div_le_one ht).mpr hrt
    apply (measure_mono hsub').trans
    apply (hh i P hP b (r/t) (by positivity) hr').trans
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul
      ((Finset.single_le_sum (f:=S) (fun j _ => (hS j).le) (Finset.mem_univ i)).trans
        (le_max_right _ _))
      (Real.rpow_le_rpow_of_exponent_ge (by positivity) hr' (ha' i (hα i)))
      (by positivity) hd.le
  · apply (measure_mono (subset_univ _)).trans
    rw [measure_univ, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (one_le_mul_of_one_le_of_one_le hD
      (Real.one_le_rpow ((one_le_div ht).mpr (le_of_not_ge hrt)) ha.le))

#print axioms independent
end ConditionalPowers.PinSlab
