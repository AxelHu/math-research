import ConditionalPowers.WholePrefixDeletion
import Mathlib.Tactic
noncomputable section
open Real Set MeasureTheory
namespace ConditionalPowers.GridResidualTime

/-- Replacing arbitrary M by the preceding completed geometric block costs
one multiplicative constant, not a change in the desired dimension. -/
theorem time (m M : ℝ) (hm : 1<m) (hM : 1≤M) :
    let n := ⌊log M/log m⌋₊
    m^n≤M ∧ ∀ a : ℝ,0≤a → exp (-a*n)≤exp a*M^(-a/log m) := by
  intro n
  have hl := log_pos hm
  have hm0 := zero_lt_one.trans hm
  have hM0 := zero_lt_one.trans_le hM
  have h0 : 0≤log M/log m := div_nonneg (log_nonneg hM) hl.le
  have h₁ : (n:ℝ)*log m≤log M := (le_div_iff₀ hl).mp (Nat.floor_le h0)
  have h₂ : log M/log m<(n:ℝ)+1 := Nat.lt_floor_add_one _
  refine ⟨(log_le_log_iff (pow_pos hm0 _) hM0).mp (by rwa [log_pow]),?_⟩
  intro a ha
  rw [rpow_def_of_pos hM0,← exp_add]
  apply exp_le_exp.mpr
  have h := mul_le_mul_of_nonneg_left (le_of_lt h₂) ha
  calc
    -a*(n:ℝ) ≤ a-a*(log M/log m) := by linarith
    _ = _ := by ring

variable {X Z Y : Type*} [MeasurableSpace X] [MeasurableSpace Z] [MeasurableSpace Y]
  [PseudoMetricSpace Y] [BorelSpace Y]

/-- Push the restriction itself through the original coding. All test
maps then use the very same positive submeasure, dominated by the full
unrestricted law, and pay exactly the discarded original probability. -/
theorem push (μ : Measure X) [IsProbabilityMeasure μ] (f : X→Z) (hf : Measurable f)
    (bad : Set X) (hb : MeasurableSet bad) :
    let τ := (μ.restrict badᶜ).map f
    τ≤μ.map f ∧ 1-τ.real univ=μ.real bad ∧
      ∀ (Q : Z→Y) (_:Measurable Q) (y:Y) (r:ℝ),
        (τ.map Q).real (Metric.closedBall y r)=(μ.restrict badᶜ).real ((Q ∘ f) ⁻¹' Metric.closedBall y r) := by
  intro τ
  have hu : τ.real univ=μ.real badᶜ := by
    change (((μ.restrict badᶜ).map f) univ).toReal=_
    rw [Measure.map_apply hf MeasurableSet.univ,preimage_univ,Measure.restrict_apply_univ]
    rfl
  refine ⟨Measure.map_mono Measure.restrict_le_self hf,?_,?_⟩
  · rw [hu,measureReal_compl hb,probReal_univ]
    ring
  · intro Q hQ y r
    change ((((μ.restrict badᶜ).map f).map Q) (Metric.closedBall y r)).toReal=_
    rw [Measure.map_map hQ hf,Measure.map_apply (hQ.comp hf) Metric.isClosed_closedBall.measurableSet]
    rfl
#print axioms time
#print axioms push
end ConditionalPowers.GridResidualTime
