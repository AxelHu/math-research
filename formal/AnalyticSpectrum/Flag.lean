import AnalyticSpectrum.FlagGap

/-! The finite nested Gibbs formula on a flag of occupied labels.
The optimizing probability at the finest level is unique, including at zero.
No regularity, limit or dimension assertion about a geometric source is used. -/

noncomputable section

namespace AnalyticSpectrum.LabelFlag

open Finset Real

universe u

variable {I : Type u} {q : ℝ} (f : LabelFlag I q)

theorem discrepancies_self : ∀ [Fintype I] (a : I → ℝ), f.discrepancies a a = 0 := by
  induction f with
  | last =>
    intro _ a
    rw [discrepancies, KL_self, mul_zero]
  | step _ _ g _ _ ih =>
    intro _ a
    rw [discrepancies, KL_self, mul_zero, zero_add, ih (cell g a)]

/-- At order zero the answer and optimizer depend only on the occupied flag. -/
theorem zero_independent (hq : q = 0) : ∀ [Fintype I] (p p' : I → ℝ),
    f.partition p = f.partition p' ∧ f.optimizer p = f.optimizer p' := by
  cases f with
  | last =>
    intro _ p p'
    simp [partition, optimizer, hq, powerSum_zero, funext_iff, tilt_zero]
  | @step _ _ _ _ q r _ _ _ _ _ =>
    intro _ p p'
    have he : powered p q r = powered p' q r := by
      funext i
      rw [hq, powered_zero, powered_zero]
    rw [partition, partition, optimizer, optimizer, he]
    exact ⟨rfl, rfl⟩

variable [Fintype I] [Nonempty I] {p a : I → ℝ}

theorem gibbs_le (hp : ∀ i, 0 < p i) (ha : IsLaw a) :
    f.weighted a - q * KL a p ≤ log (f.partition p) := by
  have hb := (f.optimizer_valid hp).2
  have hn := KL_nonneg ha hb.1 (fun i _ => hb.2 i)
  exact sub_nonneg.mp ((mul_nonneg f.first_pos.le hn).trans (f.stability hp ha))

theorem gibbs_eq_iff (hp : ∀ i, 0 < p i) (ha : IsLaw a) :
    f.weighted a - q * KL a p = log (f.partition p) ↔ a = f.optimizer p := by
  have hb := (f.optimizer_valid hp).2
  have hs : ∀ i, 0 < a i → 0 < f.optimizer p i := fun i _ => hb.2 i
  constructor
  · intro he
    have h := f.stability hp ha
    rw [he, sub_self] at h
    have hn := KL_nonneg ha hb.1 hs
    have hl : KL a (f.optimizer p) ≤ 0 := by
      apply (mul_le_mul_iff_right₀ f.first_pos).mp
      rw [mul_zero]
      exact h
    exact (KL_eq_zero_iff ha hb.1 hs).mp (le_antisymm hl hn)
  · intro he
    subst a
    have h := f.gibbs_gap hp hb.1
    rw [KL_self, f.discrepancies_self, mul_zero, add_zero] at h
    exact (sub_eq_zero.mp h).symm

/-- The finite maximum in the original entropy-increment formulation.
The optimizer is the explicit backward law, with no claimed existence of
an optimizer for a limiting geometric variational problem. -/
theorem nested_gibbs (hp : ∀ i, 0 < p i) :
    0 < f.partition p ∧ IsLaw (f.optimizer p) ∧ (∀ i, 0 < f.optimizer p i) ∧
    IsGreatest {x : ℝ | ∃ a : I → ℝ, IsLaw a ∧ x = f.weighted a - q * KL a p}
      (log (f.partition p)) ∧
    ∀ a : I → ℝ, IsLaw a →
      (f.weighted a - q * KL a p = log (f.partition p) ↔ a = f.optimizer p) := by
  obtain ⟨hz, hb, hpos⟩ := f.optimizer_valid hp
  refine ⟨hz, hb, hpos, ?_, fun _ ha => f.gibbs_eq_iff hp ha⟩
  constructor
  · exact ⟨f.optimizer p, hb, ((f.gibbs_eq_iff hp hb).2 rfl).symm⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact f.gibbs_le hp ha

/-- The same maximum after telescoping to conditional entropies. -/
theorem conditional_gibbs (hp : ∀ i, 0 < p i) :
    IsGreatest {x : ℝ | ∃ a : I → ℝ, IsLaw a ∧
      x = f.conditional a + q * ∑ i, a i * log (p i)}
      (log (f.partition p)) := by
  simp_rw [← f.objective_eq hp]
  exact (f.nested_gibbs hp).2.2.2.1

end AnalyticSpectrum.LabelFlag
