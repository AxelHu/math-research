import SparseReturns.Conductor

/-!
# The event of admitting a reduced rational approximation

The numerator ranges over all integers, which includes approximation
across the cut of the circle. The witness is quantified under the event.
-/

open Real MeasureTheory TwoStrips FibreEntropy

namespace SparseReturns
noncomputable section

def admissible (T R : ℝ) (d f : ℕ) (a : ℤ) : Prop :=
  0 < d ∧ d.Coprime 6 ∧ d.Coprime a.natAbs ∧ Conductor d f ∧
  T/4 ≤ log d ∧ log d ≤ R ∧ log f ≤ T^2/(2000*log d)

def approximated (T R : ℝ) : Set ℝ :=
  {x | ∃ (d f : ℕ) (a : ℤ), admissible T R d f a ∧
    |x-(a:ℝ)/d| ≤ exp (-5*exp T)}

theorem exact_signed_fraction {d : ℕ} {a : ℤ}
    (hd : 0 < d) (ha : d.Coprime a.natAbs) :
    Exact d ((a:ℝ)/d) := by
  intro n
  have hp : 0 < (d:ℝ) := by positivity
  constructor
  · rintro ⟨k,hk⟩
    have he : (d:ℤ) ∣ n*a := by
      refine ⟨k, ?_⟩
      apply Int.cast_injective (α := ℝ)
      rw [← mul_div_assoc, div_eq_iff hp.ne'] at hk
      push_cast
      rw [hk,mul_comm]
    apply ha.dvd_of_dvd_mul_right
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr he
  · rintro ⟨t,rfl⟩
    refine ⟨(t:ℤ)*a, ?_⟩
    push_cast
    field_simp

theorem approximated_measurable (T R : ℝ) : MeasurableSet (approximated T R) := by
  simp only [approximated, Set.setOf_exists]
  refine MeasurableSet.iUnion fun d => MeasurableSet.iUnion fun f =>
    MeasurableSet.iUnion fun a => ?_
  by_cases h : admissible T R d f a
  · simp only [h, true_and]
    have hcont : Continuous (fun x : ℝ => |x-(a:ℝ)/d|) :=
      (continuous_id.sub continuous_const).abs
    exact measurableSet_le hcont.measurable measurable_const
  · simp [h]

theorem short_core {d f : ℕ} {T : ℝ} (hT : 100 ≤ T)
    (hd : T/4 ≤ log d) (hF : log f ≤ T^2/(2000*log d))
    : f < d := by
  have hp : 0 < log d := by linarith
  have hh : log f < log d := by
    refine hF.trans_lt ((div_lt_iff₀ (by positivity)).mpr ?_)
    nlinarith [mul_le_mul hd hd (by linarith) hp.le]
  by_contra! he
  exact (not_le.mpr hh) (Real.log_le_log
    (zero_lt_one.trans ((Real.log_pos_iff (by positivity : (0:ℝ) ≤ d)).mp hp))
    (by exact_mod_cast he))

/-- Every reduced denominator in the event may have its own reachable
principal residue and its own high-order difference. -/
theorem adaptive_approximation {T R : ℝ}
    {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h₂ : Invariant μ 2) (h₃ : Invariant μ 3)
    (hT : 100 ≤ T) (hR : 0 < R) :
    μ.real (approximated T R) * T^2 ≤ 1536*R*gridEntropy μ (resolution T) := by
  apply adaptive_return h₂ h₃ hT hR (approximated_measurable T R)
  rintro x ⟨d,f,a,⟨hd,hc,ha,hf,hmin,hmax,hF⟩,hx⟩
  exact ⟨d,(a:ℝ)/d,hmin,hmax,
    hf.accessible hc (short_core hT hmin hF) hF,exact_signed_fraction hd ha,hx⟩

end
end SparseReturns
