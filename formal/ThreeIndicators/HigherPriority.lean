import ThreeIndicators.HigherMeasures

/-! Probabilities of all choice events and the expected cost of a priority allocation. -/

noncomputable section
namespace ThreeIndicators.Priority
open Finset MeasureTheory

variable {ι α : Type*} [Fintype ι] [LinearOrder ι] [Fintype α]

def remaining (σ : Equiv.Perm ι) (i : ι) : Finset ι := univ.filter fun j => σ i ≤ σ j

theorem mem_remaining (σ : Equiv.Perm ι) (i j : ι) : j ∈ remaining σ i ↔ σ i ≤ σ j := by
  simp [remaining]

def event (ρ : α → ℝ) (π : α → Equiv.Perm ι) (e : ι × Finset ι) :=
  ∑ a : α, if remaining (π a) e.1 = e.2 then ρ a else 0

theorem step_sum (σ : Equiv.Perm ι) (f : ι × Finset ι → ℝ) :
    ∑ e ∈ edges ι, (if remaining σ e.1 = e.2 then f e else 0) =
      ∑ i : ι, f (i,remaining σ i) := by
  rw [edges_sum]
  apply sum_congr rfl
  intro i _
  rw [sum_eq_single (remaining σ i)]
  · simp [mem_remaining]
  · intro T _ ht
    simp [Ne.symm ht]
  · simp

theorem expectation (ρ : α → ℝ) (π : α → Equiv.Perm ι) (f : ι × Finset ι → ℝ) :
    ∑ e ∈ edges ι, event ρ π e * f e =
      ∑ a : α, ρ a * ∑ i : ι, f (i,remaining (π a) i) := by
  simp only [event,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [← step_sum,mul_sum]
  apply sum_congr rfl
  intro e _
  split <;> simp

variable {Ω : Type*} {T : ι → Set Ω}

def chosen (T : ι → Set Ω) (σ : Equiv.Perm ι) (i : ι) := available T (i,remaining σ i)

theorem chosen_subset (T : ι → Set Ω) (σ : Equiv.Perm ι) (i : ι) : chosen T σ i ⊆ T i :=
  fun ω h => (mem_active i ω).mp h.1

theorem chosen_disjoint (T : ι → Set Ω) (σ : Equiv.Perm ι) :
    Pairwise (fun i j => Disjoint (chosen T σ i) (chosen T σ j)) := by
  intro i j hij
  exact Set.disjoint_left.mpr fun _ hi hj => hij (σ.injective (le_antisymm
    ((mem_remaining σ i j).mp (hi.2 hj.1)) ((mem_remaining σ j i).mp (hj.2 hi.1))))

variable [MeasurableSpace Ω] {p q : ℝ} {h : ι → ℝ}

def spend (μ : Measure Ω) (q : ℝ) (h : ι → ℝ) (E : ι → Set Ω) :=
  ∑ i, (h i)^(q-1) * (μ.real (E i))^q

def costs (μ : Measure Ω) (q : ℝ) (h : ι → ℝ) (T : ι → Set Ω) : Set ℝ :=
  {v | ∃ E : ι → Set Ω, (∀ i, MeasurableSet (E i)) ∧ (∀ i, E i ⊆ T i) ∧
    Pairwise (fun i j => Disjoint (E i) (E j)) ∧ v = spend μ q h E}

theorem chosen_cost (μ : Measure Ω) (q : ℝ) (h : ι → ℝ)
    (hT : ∀ i, MeasurableSet (T i)) (σ : Equiv.Perm ι) :
    spend μ q h (chosen T σ) ∈ costs μ q h T :=
  ⟨_,fun i => available_measurable hT (i,remaining σ i),chosen_subset T σ,chosen_disjoint T σ,rfl⟩

omit [LinearOrder ι] in
theorem costs_bounded (μ : Measure Ω) [IsFiniteMeasure μ] (T : ι → Set Ω)
    (hh : ∀ i, 0 < h i) (hq : 0 < q) : BddAbove (costs μ q h T) := by
  refine ⟨spend μ q h T,?_⟩
  rintro _ ⟨E,_,he,_,rfl⟩
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow measureReal_nonneg (measureReal_mono (he i)) hq.le)
    (Real.rpow_nonneg (hh i).le _)

theorem spend_eq (μ : Measure Ω) (T : ι → Set Ω) (σ : Equiv.Perm ι)
    (hpq : p.HolderConjugate q) (hh : ∀ i, 0 < h i) :
    ∑ i, (amount μ p h T (i,remaining σ i))^q = spend μ q h (chosen T σ) := by
  apply sum_congr rfl
  intro i _
  simp only [amount,chosen,Real.mul_rpow (Real.rpow_nonneg (hh i).le _) measureReal_nonneg,
    ← Real.rpow_mul (hh i).le,inv_mul_eq_div,hpq.symm.div_conj_eq_sub_one]

theorem expected_spend (μ : Measure Ω) [IsFiniteMeasure μ]
    (hpq : p.HolderConjugate q) (hh : ∀ i, 0 < h i) (hT : ∀ i, MeasurableSet (T i))
    {ρ : α → ℝ} (π : α → Equiv.Perm ι) (hρ : ∀ a, 0 ≤ ρ a) (hs : ∑ a, ρ a = 1) :
    ∑ e ∈ edges ι, event ρ π e * (amount μ p h T e)^q ≤ sSup (costs μ q h T) := by
  rw [expectation ρ π (fun e => (amount μ p h T e)^q)]
  calc
    _ ≤ ∑ a, ρ a * sSup (costs μ q h T) := by
      apply sum_le_sum
      intro a _
      rw [spend_eq μ T (π a) hpq hh]
      exact mul_le_mul_of_nonneg_left (le_csSup (costs_bounded μ T hh hpq.symm.pos)
        (chosen_cost μ q h hT (π a))) (hρ a)
    _ = _ := by rw [← sum_mul,hs,one_mul]

end ThreeIndicators.Priority
