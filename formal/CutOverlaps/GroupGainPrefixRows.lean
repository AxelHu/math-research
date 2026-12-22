import CutOverlaps.GroupGainPrefixEntropy
import MobiusOverlaps.Prefix

/-! A row of the weighted prefix experiment. A nonnegative prefix
weight is constant on every parent cell, including cells of mass
zero. No conditional probability on such a cell is needed. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Set
namespace CutOverlaps.GroupGain.Prefix
open Dictionary Cells Angles

variable {A Y : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Finite A]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] [Finite Y] {b : ℕ}
    (p : Process A) (μ : Measure Y) [IsProbabilityMeasure μ]
    (x : Y → ℤ) (s : Word A b → ℤ)

theorem paid_row {i l D : ℕ} {weight : Path A → ℝ} {reward : ℝ}
    (depends : Depends i weight)
    (bounds : ∀ w, 0 ≤ weight w ∧ weight w ≤ D)
    (paid : ∀ w, 0 < weight w →
      reward * p.law.real (cylinder 0 (block 0 i w)) ≤
      Step.profit (μ.prod p.law) (O x s) (R A Y (i+l)) (univ ×ˢ cylinder 0 (block 0 i w))) :
    reward * (∫ w, weight w ∂p.law) ≤
      D * (profile p μ x s i - profile p μ x s (i+l)) := by
  let ν := μ.prod p.law
  let f : Y × Path A → ℝ := fun z => weight z.2
  have known : (R A Y i).Known f := fun _ _ h => depends h
  have it := known.integrable ν
  have proj : (∫ z, f z ∂ν) = ∫ w, weight w ∂p.law := by
    rw [integral_prod _ it]
    simp only [f,integral_const,probReal_univ,one_smul]
  rw [← proj,← setIntegral_univ,(R A Y i).integral_sum ν MeasurableSet.univ it,
    reduction p μ x s (Nat.le_add_right i l),Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun V hv => ?_
  obtain ⟨z,rfl⟩ := (R A Y i).represented hv
  have eq : EqOn f (fun _ => weight z.2) ((R A Y i).atPoint z) :=
    fun t ht => known z t ht
  have nn := Step.profit_nonneg ν ((R A Y i).meas z) (O x s) (R A Y (i+l))
  rw [univ_inter,setIntegral_congr_fun ((R A Y i).meas z) eq,setIntegral_const,
    smul_eq_mul,R_at,measureReal_prod_prod,probReal_univ,one_mul,← mul_assoc]
  rw [R_at] at nn
  obtain ⟨lo,hi⟩ := bounds z.2
  rcases lo.eq_or_lt with hz|pos
  · rw [← hz, mul_zero]
    exact mul_nonneg (by positivity) nn
  exact (mul_le_mul_of_nonneg_right (paid z.2 pos) lo).trans
    (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hi nn)

end CutOverlaps.GroupGain.Prefix
