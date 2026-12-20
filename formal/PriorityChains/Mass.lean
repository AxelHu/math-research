import PriorityChains.Charges

/-! Integrating the recursive split without assuming continuity of a divided difference. -/

noncomputable section
namespace PriorityChains
open Finset MeasureTheory ThreeIndicators.Priority

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι]

def integrand (T : ι → Set Ω) (h : ι → ℝ) (S : Finset ι) (f : ℝ → ℝ) (ω : Ω) :=
  contribution h S f (active T ω)

def part (T : ι → Set Ω) (h : ι → ℝ) (S : Finset ι) (f : ℝ → ℝ) (i : ι) (ω : Ω) :=
  h i * ((available T (i,S)).indicator (fun _ => f (total h S)) ω +
    integrand T h (S.erase i) (step f (total h S)) ω)

theorem integrand_empty (T : ι → Set Ω) (h : ι → ℝ) (f : ℝ → ℝ) :
    integrand T h ∅ f = 0 := by
  funext ω
  by_cases ha : active T ω = ∅
  · simp [integrand,contribution,ha,total]
  simp [integrand,contribution,ha]

theorem integrand_split (T : ι → Set Ω) (h : ι → ℝ) (S : Finset ι) (f : ℝ → ℝ) :
    integrand T h S f = fun ω => ∑ i ∈ S, part T h S f i ω := by
  funext ω
  rw [integrand,split_contribution]
  apply sum_congr rfl
  intro i _
  by_cases hA : i ∈ active T ω ∧ active T ω ⊆ S <;>
    simp [part,integrand,available,hA]

variable [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] {T : ι → Set Ω}

theorem integrand_integrable (hT : ∀ i, MeasurableSet (T i)) (h : ι → ℝ)
    (S : Finset ι) (f : ℝ → ℝ) : Integrable (integrand T h S f) μ := by
  induction S using Finset.strongInductionOn generalizing f with
  | _ S ih =>
    rw [integrand_split]
    apply integrable_finset_sum
    intro i hi
    exact (((integrable_const _).indicator (available_measurable hT (i,S))).add
      (ih (S.erase i) (erase_ssubset hi) (step f (total h S)))).const_mul _

def mass (T : ι → Set Ω) (h : ι → ℝ) (S : Finset ι) (f : ℝ → ℝ) :=
  ∫ ω, integrand T h S f ω ∂μ

omit [IsFiniteMeasure μ] in
theorem mass_empty (T : ι → Set Ω) (h : ι → ℝ) (f : ℝ → ℝ) :
    mass μ T h ∅ f = 0 := by simp [mass,integrand_empty]

theorem mass_split (hT : ∀ i, MeasurableSet (T i)) (h : ι → ℝ)
    (S : Finset ι) (f : ℝ → ℝ) :
    mass μ T h S f = ∑ i ∈ S, h i * (f (total h S) * μ.real (available T (i,S)) +
      mass μ T h (S.erase i) (step f (total h S))) := by
  have h₁ (i : ι) := (integrable_const (μ := μ) (f (total h S))).indicator
    (available_measurable hT (i,S))
  have h₂ (i : ι) := integrand_integrable μ hT h (S.erase i) (step f (total h S))
  have hp (i : ι) : Integrable (part T h S f i) μ := ((h₁ i).add (h₂ i)).const_mul _
  rw [mass,integrand_split,integral_finset_sum S (fun i _ => hp i)]
  apply sum_congr rfl
  intro i _
  unfold part
  rw [integral_const_mul,integral_add (h₁ i) (h₂ i),
    integral_indicator_const _ (available_measurable hT (i,S)),smul_eq_mul,mul_comm _ (f _)]
  rfl

end PriorityChains
