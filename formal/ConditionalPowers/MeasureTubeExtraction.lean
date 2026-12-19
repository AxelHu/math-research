import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic

/-! Measurable cell extraction for the square-window lemma. The index set of tubes
need not be countable. Termination uses the mass budget, not atom counts. -/
noncomputable section
open Set MeasureTheory
namespace ConditionalPowers.MeasureTubeExtraction
variable {X J : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (T : J → Set X) (hT : ∀ j, MeasurableSet (T j))

include hT

theorem extract (S : Set X) (hS : MeasurableSet S) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (R : Set X) (Q : Finset J), MeasurableSet R ∧ R ⊆ S ∧
      (∀ j, μ.real (R ∩ T j) ≤ δ) ∧
      (∀ x ∈ S, x ∉ R → ∃ j ∈ Q, x ∈ T j) ∧
      Q.card * δ + μ.real R ≤ μ.real S := by
  classical
  obtain ⟨n, hn⟩ := exists_nat_ge (μ.real S / δ)
  have hn' : μ.real S ≤ (n : ℝ) * δ := (div_le_iff₀ hδ).mp hn
  clear hn
  induction n generalizing S with
  | zero =>
    refine ⟨S, ∅, hS, Subset.rfl, ?_, by simp, by simp⟩
    intro j
    have := measureReal_mono (μ := μ) (inter_subset_left (s := S) (t := T j))
    simp at hn'
    linarith
  | succ n ih =>
    by_cases h : ∀ j, μ.real (S ∩ T j) ≤ δ
    · exact ⟨S, ∅, hS, Subset.rfl, h, by simp, by simp⟩
    push Not at h
    obtain ⟨j, hj⟩ := h
    have hsum := measureReal_inter_add_diff (μ := μ) (s := S) (hT j)
    have hrem : μ.real (S \ T j) ≤ (n : ℝ) * δ := by
      push_cast at hn'
      linarith
    obtain ⟨R, Q, hR, hRS, hcap, hcov, hpay⟩ := ih _ (hS.diff (hT j)) hrem
    refine ⟨R, insert j Q, hR, hRS.trans diff_subset, hcap, ?_, ?_⟩
    · intro x hx hnR
      by_cases hxt : x ∈ T j
      · exact ⟨j, Finset.mem_insert_self _ _, hxt⟩
      obtain ⟨k, hk, hxk⟩ := hcov x ⟨hx, hxt⟩ hnR
      exact ⟨k, Finset.mem_insert_of_mem hk, hxk⟩
    · have hc : ((insert j Q).card : ℝ) ≤ Q.card + (1 : ℝ) := by
        exact_mod_cast Finset.card_insert_le j Q
      linarith [mul_le_mul_of_nonneg_right hc hδ.le]

/-- A cell of positive mass yields a genuine weighted subprobability, with
recovery of the original restriction, an all-tube cap, and a finite cover
of the complement. Later first-scale assignments can further restrict R. -/
theorem normalized_cell (S : Set X) (hS : MeasurableSet S) (hw : 0 < μ.real S)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (R : Set X) (Q : Finset J) (ν : Measure X), MeasurableSet R ∧ R ⊆ S ∧
      ν univ ≤ 1 ∧ ν (Sᶜ) = 0 ∧ (ENNReal.ofReal (μ.real S)) • ν = μ.restrict R ∧
      (∀ j, ν (T j) ≤ ENNReal.ofReal ε) ∧
      (∀ x ∈ S, x ∉ R → ∃ j ∈ Q, x ∈ T j) ∧
      (Q.card : ℝ) ≤ ε⁻¹ := by
  classical
  obtain ⟨R,Q,hR,hRS,hcap,hcov,hpay⟩ := extract μ T hT S hS (mul_pos hε hw)
  let w := ENNReal.ofReal (μ.real S)
  have hw0 : w ≠ 0 := (ENNReal.ofReal_pos.mpr hw).ne'
  have hwt : w ≠ ⊤ := ENNReal.ofReal_ne_top
  have hwμ : w = μ S := ofReal_measureReal
  refine ⟨R, Q, w⁻¹ • μ.restrict R, hR, hRS, ?_, ?_, ?_, ?_, hcov, ?_⟩
  · simp only [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
    calc
      _ ≤ w⁻¹ * w := mul_le_mul_right (hwμ ▸ measure_mono hRS) _
      _ = 1 := ENNReal.inv_mul_cancel hw0 hwt
  · have hnull : Sᶜ ∩ R = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx => hx.1 (hRS hx.2)
    simp [Measure.smul_apply, Measure.restrict_apply hS.compl, hnull]
  · rw [← smul_assoc, smul_eq_mul, ENNReal.mul_inv_cancel hw0 hwt, one_smul]
  · intro j
    have hh := ENNReal.ofReal_le_ofReal (hcap j)
    rw [ofReal_measureReal, ENNReal.ofReal_mul hε.le, Set.inter_comm R] at hh
    simp only [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply (hT j)]
    calc
      _ ≤ w⁻¹ * (ENNReal.ofReal ε * w) := mul_le_mul_right hh _
      _ = ENNReal.ofReal ε := by rw [mul_left_comm, ENNReal.inv_mul_cancel hw0 hwt, mul_one]
  · rw [← one_div, le_div_iff₀ hε]
    have hp : (Q.card : ℝ) * ε * μ.real S ≤ 1 * μ.real S := by
      linarith [measureReal_nonneg (μ := μ) (s := R)]
    exact (le_of_mul_le_mul_right hp hw)
/-- Relative form, including zero-mass cells. The number of removed tubes
does not depend on the cell mass; no countability of the plane family is needed. -/
theorem relative_cell (S : Set X) (hS : MeasurableSet S) {ε : ℝ} (hε : 0 < ε) :
    ∃ (R : Set X) (Q : Finset J), MeasurableSet R ∧ R ⊆ S ∧
      (∀ j, μ.real (R ∩ T j) ≤ ε * μ.real S) ∧
      (∀ x ∈ S, x ∉ R → ∃ j ∈ Q, x ∈ T j) ∧ (Q.card : ℝ) ≤ ε⁻¹ := by
  classical
  by_cases hw : 0 < μ.real S
  · obtain ⟨R,Q,hR,hRS,hcap,hcov,hpay⟩ := extract μ T hT S hS (mul_pos hε hw)
    refine ⟨R,Q,hR,hRS,hcap,hcov,?_⟩
    rw [← one_div, le_div_iff₀ hε]
    apply le_of_mul_le_mul_right (a := μ.real S) _ hw
    linarith [measureReal_nonneg (μ := μ) (s := R)]
  · have hz : μ.real S = 0 := le_antisymm (not_lt.mp hw) measureReal_nonneg
    refine ⟨S, ∅, hS, Subset.rfl, ?_, by simp, by simp [hε.le]⟩
    intro j
    have hm := measureReal_mono (μ:=μ) (inter_subset_left (s:=S) (t:=T j))
    simpa [hz] using hm
end ConditionalPowers.MeasureTubeExtraction
