import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic

/-! A positive-probability letter in one system gives an absolutely
continuous component of the full independent product, with no
separation or uniqueness of addresses. -/
noncomputable section
namespace ProductFibres.Arm
open Function MeasureTheory Finset
open scoped ENNReal
variable {I : Type*} [DecidableEq I] {X : I → Type*} [∀ i, MeasurableSpace (X i)]

def act (i : I) (f : X i → X i) (x : ∀ j, X j) : ∀ j, X j := update x i (f (x i))

theorem measurable (i : I) {f : X i → X i} (hf : Measurable f) :
    Measurable (act i f) := by
  refine measurable_pi_lambda _ fun j => ?_
  by_cases h : j = i
  · subst j
    simpa only [act,update_self] using hf.comp (measurable_pi_apply i (X:=X))
  · simpa only [act,update_of_ne h] using measurable_pi_apply j (X:=X)

omit [∀ i, MeasurableSpace (X i)] in
theorem preimage (i : I) (f : X i → X i) (s : ∀ j, Set (X j)) :
    act i f ⁻¹' (Set.univ.pi s) = Set.univ.pi (update s i (f ⁻¹' s i)) := by
  ext x
  rw [Set.mem_preimage,Set.mem_univ_pi,Set.mem_univ_pi]
  apply forall_congr'
  intro j
  by_cases h : j = i
  · subst j
    simp [act]
  · simp [act,h]

variable [Fintype I] (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
  {A : Type*} [Fintype A]

theorem rectangle (i : I) {f : X i → X i} (hf : Measurable f)
    (s : ∀ j, Set (X j)) (hs : ∀ j, MeasurableSet (s j)) :
    ((Measure.pi μ).map (act i f)) (Set.univ.pi s) =
      (μ i).map f (s i) * ∏ j ∈ univ.erase i, μ j (s j) := by
  rw [Measure.map_apply (measurable i hf) (.univ_pi hs),preimage,Measure.pi_pi,
    Measure.map_apply hf (hs i),← mul_prod_erase _ _ (mem_univ i),update_self]
  congr 1
  exact prod_congr rfl fun j hj => by rw [update_of_ne (mem_erase.mp hj).1]

theorem mixture (i : I) (p : A → ℝ≥0∞) (f : A → X i → X i) (hf : ∀ a, Measurable (f a))
    (hs : μ i = ∑ a, p a • (μ i).map (f a)) :
    Measure.pi μ = ∑ a, p a • (Measure.pi μ).map (act i (f a)) := by
  refine Measure.pi_eq ?_
  intro s hm
  rw [Measure.finset_sum_apply,← mul_prod_erase _ (fun j => μ j (s j)) (mem_univ i)]
  conv_rhs =>
    lhs
    rw [hs,Measure.finset_sum_apply]
  rw [sum_mul]
  apply sum_congr rfl
  intro a _
  rw [Measure.smul_apply,Measure.smul_apply,rectangle μ i (hf a) s hm,smul_mul_assoc]

theorem dominated (i : I) (p : A → ℝ≥0∞) (f : A → X i → X i) (hf : ∀ a, Measurable (f a))
    (hs : μ i = ∑ a, p a • (μ i).map (f a)) (a : A) (hp : 0 < p a) :
    (Measure.pi μ).map (act i (f a)) ≪ Measure.pi μ := by
  have hsum := mixture μ i p f hf hs
  rw [← Measure.sum_fintype] at hsum
  have hj : p a • (Measure.pi μ).map (act i (f a)) ≤ Measure.pi μ :=
    (Measure.le_sum _ a).trans_eq hsum.symm
  exact (Measure.absolutelyContinuous_smul hp.ne').trans (Measure.absolutelyContinuous_of_le hj)

end ProductFibres.Arm
