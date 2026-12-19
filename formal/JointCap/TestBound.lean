import JointCap.TestStep

noncomputable section

open MeasureTheory Real Filter Topology
open scoped ENNReal

namespace JointCap

variable {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

open scoped Classical

variable [MeasurableSpace V] {μ : Measure V} {K : Set (V →L[ℝ] Y)}
  {X : Set V} {η T q v ρ : ℝ}

variable [BorelSpace V] [IsProbabilityMeasure μ]

namespace Scheme

variable {D : Scheme μ K X η T q v ρ} {N : K → Measure V}

omit [BorelSpace V] in
theorem Super.terminal (h : D.Super N) (hq : 1 < q) (hv : 0 ≤ v)
    (P : K) (f : Test V) {t : ℝ} (ht : t ≤ T) :
    normalizedMoment q v t (f.avg μ) ≤
      exp ((q - 1) * (v * T)) * (f.power (zero_lt_one.trans hq).le).avg (N P) := by
  letI := h.finite P
  rw [normalizedMoment, mul_comm]
  exact mul_le_mul
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht hv)
      (sub_nonneg.mpr hq.le)))
    ((f.jensen hq).trans (Test.avg_mono _ (h.base P)))
    (Real.rpow_nonneg (f.avg_nonneg μ) q) (exp_pos _).le

theorem Super.bound_nat (h : D.Super N)
    (hX : MeasurableSet X) (hμ : ∀ᵐ x ∂μ, x ∈ X) (hη : 0 ≤ η)
    (hq : 1 < q) (hv : 0 ≤ v) (n : ℕ)
    (P : K) (A : Part X P.val η) (f : Test V) (hf : A.Supports f) (ht : A.time ≤ T + n) :
    normalizedMoment q v A.time (f.avg μ) ≤
      exp ((q - 1) * (v * T)) * (f.power (zero_lt_one.trans hq).le).avg (N P) := by
  induction n generalizing P A f with
  | zero =>
    rw [Nat.cast_zero, add_zero] at ht
    exact h.terminal hq hv P f ht
  | succ n ih =>
    rcases le_total A.time T with he | he
    · exact h.terminal hq hv P f he
    let B := D.block P
    let C := exp ((q - 1) * (v * T))
    let g := f.power (zero_lt_one.trans hq).le
    haveI := h.finite P
    calc
      _ ≤ ∑ i, B.factor i * normalizedMoment q v (A.time - B.family.duration i)
          ((B.nextTest i f).avg μ) := B.test_step hf hμ hq he
      _ ≤ ∑ i, B.factor i * (C * (B.nextTest i g).avg (N (D.child P i))) := by
        apply Finset.sum_le_sum
        intro i _
        apply mul_le_mul_of_nonneg_left _ (B.factor_pos i).le
        have ht' : (B.descend hX hη i A).time ≤ T + n := by
          change A.time - B.family.duration i ≤ T + n
          rw [Nat.cast_succ] at ht
          linarith only [ht, (B.duration i).1]
        exact ih (D.child P i) (B.descend hX hη i A) (B.nextTest i f)
          (B.supports_next hf hX hη i) ht'
      _ = C * g.avg (D.transfer N P) := by
        rw [D.transfer_avg P N h.finite g, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => mul_left_comm (B.factor i) C
          ((B.nextTest i g).avg (N (D.child P i)))
      _ ≤ _ := mul_le_mul_of_nonneg_left (g.avg_mono (h.step P)) (exp_pos _).le

/-- Dual estimate for every bounded nonnegative test in the tube.
The supermeasure can dominate the base and transfer separately. -/
theorem Super.bound (h : D.Super N)
    (hX : MeasurableSet X) (hμ : ∀ᵐ x ∂μ, x ∈ X) (hη : 0 ≤ η)
    (hq : 1 < q) (hv : 0 ≤ v) (P : K)
    (A : Part X P.val η) (f : Test V) (hf : A.Supports f) :
    normalizedMoment q v A.time (f.avg μ) ≤
      exp ((q - 1) * (v * T)) * (f.power (zero_lt_one.trans hq).le).avg (N P) := by
  obtain ⟨n, hn⟩ := exists_nat_ge (A.time - T)
  exact h.bound_nat hX hμ hη hq hv n P A f hf (by linarith)

end Scheme

end JointCap
