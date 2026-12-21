import CutOverlaps.AngleEquivalence

/-! Uniform absolute continuity of the piecewise experiment
relative to the stationary word law. Retaining a fixed positive
mass is harmless, uniformly in the word length and cut sites. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set MobiusOverlaps.Cuts
namespace CutOverlaps.Angles

variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Finite A]
    (p : Process A) {κ ε : ℝ}

theorem sample_small (k : ℕ) (tiny : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ l : ℕ, ∀ pos : Fin k → ℕ, ∀ V : Set (Word A l),
      (marginal p l).real V ≤ δ → (onWords p l pos).real V < ε := by
  obtain ⟨δ,pos,small⟩ := (p.many_cuts id (k+1)).small tiny
  refine ⟨δ,pos,?_⟩
  intro l cuts V h
  have mV := (Set.toFinite V).measurableSet
  rw [marginal,measureReal_def,Measure.map_apply (measurable_block _ _) mV] at h
  rw [onWords,←pieces_at p 0,measureReal_def,Measure.map_apply (measurable_block _ _) mV]
  exact small (locations 0 (endAt l cuts)) _ (measurable_block _ _ mV) h

theorem retained_small (k : ℕ) (kept : 0 < κ) (tiny : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ l : ℕ, ∀ pos : Fin k → ℕ, ∀ E V : Set (Word A l),
      κ ≤ (onWords p l pos).real E → (marginal p l).real V ≤ δ →
      (ProbabilityTheory.cond (onWords p l pos) E).real V < ε := by
  obtain ⟨δ,pos,small⟩ := sample_small p k (mul_pos tiny kept)
  refine ⟨δ,pos,?_⟩
  intro l cuts E V large rare
  let μ := onWords p l cuts
  haveI : IsProbabilityMeasure μ := pieces_probability p _ _ _
  have h : (ProbabilityTheory.cond μ E).real V * μ.real E = μ.real (E ∩ V) := by
    rw [measureReal_def,measureReal_def,←ENNReal.toReal_mul,measureReal_def]
    exact congrArg ENNReal.toReal (cond_mul_eq_inter (Set.toFinite E).measurableSet _ μ)
  have upper : μ.real (E ∩ V) ≤ μ.real V := measureReal_mono inter_subset_right
  exact (mul_lt_mul_iff_left₀ (kept.trans_le large)).mp
    ((h.le.trans upper).trans_lt ((small l cuts V rare).trans_le
      (mul_le_mul_of_nonneg_left large tiny.le)))

end CutOverlaps.Angles
