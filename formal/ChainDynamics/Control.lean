import ChainDynamics.Transfer
import ChainDynamics.Balance

/-! Total variation controls both independent pair events and all bounded
observations. The integral bound uses the oscillation, not twice a chosen
absolute bound. -/

noncomputable section

namespace AnalyticSpectrum.Uncross

open MeasureTheory Filter Topology

variable {X : Type*} [MeasurableSpace X]

theorem bounded_integrable {f : X → ℝ} (hf : Measurable f) {a b : ℝ}
    (ha : ∀ x, a ≤ f x) (hb : ∀ x, f x ≤ b) (ν : Measure X) [IsFiniteMeasure ν] :
    Integrable f ν := by
  refine (integrable_const (|a| + |b|)).mono' hf.aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith [ha x, hb x, neg_le_abs a, le_abs_self b, abs_nonneg a, abs_nonneg b]

theorem bounded_integral {f : X → ℝ} (hf : Measurable f) {a b : ℝ}
    (ha : ∀ x, a ≤ f x) (hb : ∀ x, f x ≤ b) (ν : Measure X) [IsFiniteMeasure ν] :
    ν.real Set.univ * a ≤ (∫ x, f x ∂ν) ∧ (∫ x, f x ∂ν) ≤ ν.real Set.univ * b := by
  have hi := bounded_integrable hf ha hb ν
  have h₁ := integral_mono (integrable_const a) hi ha
  have h₂ := integral_mono hi (integrable_const b) hb
  rw [integral_const, smul_eq_mul] at h₁ h₂
  exact ⟨h₁, h₂⟩

theorem real_prod_le (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (s : Set (X × X)) : (μ.prod ν).real s ≤ μ.real Set.univ * ν.real Set.univ := by
  have h : s ⊆ (Set.univ : Set X) ×ˢ (Set.univ : Set X) := fun _ _ => ⟨trivial, trivial⟩
  apply (measureReal_mono (μ := μ.prod ν) h).trans_eq
  rw [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul]
  rfl

namespace Transfer

variable {p : ℕ → ProbabilityMeasure X} {A B : ℕ → Measure X} (h : Transfer p A B)

include h

theorem tail_real_equal (n : ℕ) : (tail A n).real Set.univ = (tail B n).real Set.univ := by
  rw [measureReal_def, measureReal_def, h.tail_equal]

theorem integral_bound {ν : ProbabilityMeasure X} {n : ℕ}
    (he : (ν : Measure X) + tail A n = (p n : Measure X) + tail B n)
    {f : X → ℝ} (hf : Measurable f) {a b : ℝ} (ha : ∀ x, a ≤ f x) (hb : ∀ x, f x ≤ b) :
    |(∫ x, f x ∂(p n : Measure X)) - (∫ x, f x ∂(ν : Measure X))| ≤
      (tail A n).real Set.univ * (b - a) := by
  haveI := h.tailA_finite n
  haveI := h.tailB_finite n
  have hh := congrArg (fun μ : Measure X => ∫ x, f x ∂μ) he
  dsimp only at hh
  rw [integral_add_measure (bounded_integrable hf ha hb (ν : Measure X))
        (bounded_integrable hf ha hb (tail A n)),
      integral_add_measure (bounded_integrable hf ha hb (p n : Measure X))
        (bounded_integrable hf ha hb (tail B n))] at hh
  obtain ⟨hA, hA'⟩ := bounded_integral hf ha hb (tail A n)
  obtain ⟨hB, hB'⟩ := bounded_integral hf ha hb (tail B n)
  rw [← h.tail_real_equal] at hB hB'
  rw [abs_le, mul_sub]
  constructor <;> linarith

theorem pair_bound {ν : ProbabilityMeasure X} {n : ℕ}
    (he : (ν : Measure X) + tail A n = (p n : Measure X) + tail B n) (s : Set (X × X)) :
    |((p n : Measure X).prod (p n : Measure X)).real s -
      ((ν : Measure X).prod (ν : Measure X)).real s| ≤ 2 * (tail A n).real Set.univ := by
  haveI := h.tailA_finite n
  haveI := h.tailB_finite n
  let μ := (p n : Measure X)
  let ξ := (ν : Measure X)
  have h₁ := congrArg (fun m : Measure X => (m.prod ξ).real s) he
  have h₂ := congrArg (fun m : Measure X => (μ.prod m).real s) he
  dsimp only at h₁ h₂
  rw [Measure.add_prod, Measure.add_prod, measureReal_add_apply, measureReal_add_apply] at h₁
  rw [Measure.prod_add, Measure.prod_add, measureReal_add_apply, measureReal_add_apply] at h₂
  have hA := real_prod_le (tail A n) ξ s
  have hA' := real_prod_le μ (tail A n) s
  have hB := real_prod_le (tail B n) ξ s
  have hB' := real_prod_le μ (tail B n) s
  rw [← h.tail_real_equal] at hB hB'
  have hm : μ.real Set.univ = 1 := by simp [μ]
  have hx : ξ.real Set.univ = 1 := by simp [ξ]
  rw [hx, mul_one] at hA hB
  rw [hm, one_mul] at hA' hB'
  have hn (r : Measure (X × X)) : 0 ≤ r.real s := ENNReal.toReal_nonneg
  change |(μ.prod μ).real s - (ξ.prod ξ).real s| ≤ _
  rw [abs_le]
  constructor <;> linarith [hn ((tail A n).prod ξ), hn (μ.prod (tail A n)),
    hn ((tail B n).prod ξ), hn (μ.prod (tail B n))]

end Transfer

end AnalyticSpectrum.Uncross
