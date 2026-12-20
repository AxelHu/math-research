import ThreeIndicators.HigherLinear
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Integrating the expansion over any finite measure space. -/

noncomputable section
namespace ThreeIndicators.Priority
open Finset MeasureTheory

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
variable {p q : ℝ} {w h : ι → ℝ} {T : ι → Set Ω}

def active (T : ι → Set Ω) (ω : Ω) : Finset ι := by
  classical
  exact univ.filter fun i => ω ∈ T i

omit [DecidableEq ι] in
theorem mem_active (i : ι) (ω : Ω) : i ∈ active T ω ↔ ω ∈ T i := by simp [active]

def available (T : ι → Set Ω) (e : ι × Finset ι) : Set Ω :=
  {ω | e.1 ∈ active T ω ∧ active T ω ⊆ e.2}

variable [MeasurableSpace Ω]

theorem available_measurable (hT : ∀ i, MeasurableSet (T i)) (e : ι × Finset ι) :
    MeasurableSet (available T e) := by
  have he : available T e = T e.1 ∩ ⋂ i, if i ∈ e.2 then Set.univ else (T i)ᶜ := by
    ext ω
    rw [available,Set.mem_setOf_eq,mem_active,Set.mem_inter_iff,Set.mem_iInter]
    constructor
    · rintro ⟨hi,hj⟩
      refine ⟨hi,fun i => ?_⟩
      by_cases h : i ∈ e.2
      · rw [if_pos h]
        exact Set.mem_univ _
      · rw [if_neg h]
        exact fun ht => h (hj ((mem_active i ω).mpr ht))
    · rintro ⟨hi,hj⟩
      refine ⟨hi,?_⟩
      intro i ht
      by_contra h
      have hk := hj i
      rw [if_neg h] at hk
      exact hk ((mem_active i ω).mp ht)
  rw [he]
  apply (hT e.1).inter
  apply MeasurableSet.iInter
  intro i
  split
  · exact MeasurableSet.univ
  · exact (hT i).compl

def amount (μ : Measure Ω) (p : ℝ) (h : ι → ℝ) (T : ι → Set Ω) (e : ι × Finset ι) :=
  (h e.1)^p⁻¹ * μ.real (available T e)

def mixedRoot (μ : Measure Ω) (p : ℝ) (w h : ι → ℝ) (T : ι → Set Ω) :=
  ∫ ω, (weight w h (active T ω))^p⁻¹ ∂μ

omit [DecidableEq ι] in
theorem mixedRoot_nonneg (μ : Measure Ω) (p : ℝ) (T : ι → Set Ω)
    (hw : ∀ i, 0 < w i) (hh : ∀ i, 0 < h i) :
    0 ≤ mixedRoot μ p w h T :=
  integral_nonneg fun _ => Real.rpow_nonneg (weight_nonneg hw hh _) _

theorem integral_expansion (μ : Measure Ω) [IsFiniteMeasure μ] (hpq : p.HolderConjugate q)
    (hw : ∀ i, 0 < w i) (hh : ∀ i, 0 < h i) (hT : ∀ i, MeasurableSet (T i)) :
    mixedRoot μ p w h T =
      ∑ e ∈ edges ι, coefficient q w h e * amount μ p h T e := by
  let L := fun e : ι × Finset ι =>
    (available T e).indicator (fun _ => coefficient q w h e * (h e.1)^p⁻¹)
  have hL : ∀ e ∈ edges ι, Integrable (L e) μ := fun e _ =>
    (integrable_const _).indicator (available_measurable hT e)
  have he : (fun ω => (weight w h (active T ω))^p⁻¹) =
      (fun ω => ∑ e ∈ edges ι, L e ω) := by
    funext ω
    rw [← pointwise hpq hw hh (active T ω)]
    apply sum_congr rfl
    intro e _
    by_cases h : e.1 ∈ active T ω ∧ active T ω ⊆ e.2 <;>
      simp [L,available,h]
  rw [mixedRoot,he,integral_finset_sum _ hL]
  apply sum_congr rfl
  intro e _
  unfold L
  rw [integral_indicator_const _ (available_measurable hT e),
    smul_eq_mul,amount]
  ring

end ThreeIndicators.Priority
