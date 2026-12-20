import MobiusOverlaps.Comparison

/-! Direct truncation of the Radon–Nikodym derivative. A fixed
truncation works simultaneously for every bounded observation. -/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace MobiusOverlaps.Cuts

variable {X : Type*} [MeasurableSpace X] {P Q : Measure X}
  [IsFiniteMeasure P] [IsFiniteMeasure Q]

def excess (P Q : Measure X) (n : ℕ) : Set X := {x | (n : ℝ≥0∞) < Q.rnDeriv P x}

omit [IsFiniteMeasure P] [IsFiniteMeasure Q] in
theorem excess_measurable (P Q : Measure X) (n : ℕ) : MeasurableSet (excess P Q n) :=
  measurableSet_lt measurable_const (Q.measurable_rnDeriv P)

omit [IsFiniteMeasure P] in
theorem tail_tends_to_zero (ac : Q ≪ P) :
    Tendsto (fun n : ℕ => Q (excess P Q n)) atTop (𝓝 0) := by
  have small : Q (⋂ n, excess P Q n) = 0 := by
    have a : ∀ᵐ x ∂Q, Q.rnDeriv P x < ∞ := ac.ae_le (Q.rnDeriv_lt_top P)
    have h : ∀ᵐ x ∂Q, x ∉ ⋂ n, excess P Q n := by
      filter_upwards [a] with x hx
      obtain ⟨n,hn⟩ := ENNReal.exists_nat_gt hx.ne
      intro he
      exact hn.not_ge (le_of_lt (mem_iInter.mp he n))
    simpa only [not_not,setOf_mem_eq] using (ae_iff.mp h)
  have anti : Antitone (excess P Q) := by
    intro n m h x hx
    change (m:ℝ≥0∞) < Q.rnDeriv P x at hx
    exact lt_of_le_of_lt (Nat.cast_le.mpr h) hx
  have t := tendsto_measure_iInter_atTop
    (fun i => (excess_measurable P Q i).nullMeasurableSet)
    anti (μ := Q) ⟨0,measure_ne_top _ _⟩
  rw [small] at t
  exact t

theorem truncate (ac : Q ≪ P) {η : ℝ} (hη : 0 < η) :
    ∃ D : ℝ, 1 ≤ D ∧ Controls P Q D η := by
  have h := tail_tends_to_zero ac
  obtain ⟨n,hn,small⟩ := ((eventually_ge_atTop 1).and
    (h.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hη)))).exists
  refine ⟨n,by exact_mod_cast hn,?_⟩
  intro f hf one
  have m := Q.measurable_rnDeriv P
  have b := excess_measurable P Q n
  calc
    _ = ∫⁻ x, Q.rnDeriv P x * f x ∂P := by
      have e := lintegral_withDensity_eq_lintegral_mul P m hf
      rw [Q.withDensity_rnDeriv_eq P ac] at e
      exact e
    _ ≤ ∫⁻ x, (n:ℝ≥0∞) * f x + (excess P Q n).indicator (Q.rnDeriv P) x ∂P := by
      refine lintegral_mono fun x => ?_
      by_cases hx : x ∈ excess P Q n
      · rw [indicator_of_mem hx]
        calc
          _ ≤ Q.rnDeriv P x * 1 := by gcongr; exact one x
          _ ≤ _ := by rw [mul_one]; exact le_add_self
      · rw [indicator_of_notMem hx,add_zero]
        gcongr
        exact le_of_not_gt hx
    _ ≤ _ := by
      rw [lintegral_add_left (measurable_const.mul hf),lintegral_const_mul _ hf,
        lintegral_indicator b,←withDensity_apply _ b,Q.withDensity_rnDeriv_eq P ac,
        ENNReal.ofReal_natCast]
      exact add_le_add le_rfl (le_of_lt small)

end MobiusOverlaps.Cuts
