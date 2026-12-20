import ThreeIndicators.HigherPriority

/-!
The priority bound of Proposition 6, for arbitrary positive weights.
The homogeneous inequality does not require an extra normalization
on their sum.
-/

noncomputable section
namespace ThreeIndicators.Priority
open Finset MeasureTheory

variable {ι α Ω : Type*} [Fintype ι] [LinearOrder ι] [Fintype α] [MeasurableSpace Ω]

def objective (μ : Measure Ω) (p q : ℝ) (w h : ι → ℝ) (T : ι → Set Ω) :=
  (∫ ω, (∑ i : ι, (T i).indicator (fun _ => w i*h i) ω)^p⁻¹ ∂μ)^q

omit [LinearOrder ι] in
theorem objective_eq (μ : Measure Ω) (p q : ℝ) (w h : ι → ℝ) (T : ι → Set Ω) :
    objective μ p q w h T = (mixedRoot μ p w h T)^q := by
  classical
  have he (ω : Ω) : ∑ i : ι, (T i).indicator (fun _ => w i*h i) ω =
      weight w h (active T ω) := by
    rw [weight,active,sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases hi : ω ∈ T i <;> simp [hi]
  simp only [objective,mixedRoot,he]

variable {μ : Measure Ω} [IsFiniteMeasure μ] {w h : ι → ℝ} {T : ι → Set Ω}
variable {p q : ℝ} {ρ : α → ℝ} {π : α → Equiv.Perm ι}

theorem conjugate_bound (hpq : p.HolderConjugate q)
    (hw : ∀ i, 0 < w i) (hh : ∀ i, 0 < h i) (hT : ∀ i, MeasurableSet (T i))
    (hρ : ∀ a, 0 ≤ ρ a) (hs : ∑ a, ρ a = 1)
    (hπ : ∀ e ∈ edges ι, 0 < event ρ π e) (hd : 0 < sSup (costs μ q h T)) :
    (objective μ p q w h T / sSup (costs μ q h T))^((q-1)⁻¹) ≤
      ∑ e ∈ edges ι, |coefficient q w h e|^p / (event ρ π e)^(p-1) := by
  rw [objective_eq]
  apply weighted_holder _ _ (amount μ p h T) _ hpq hπ _
    (mixedRoot_nonneg μ p T hw hh) hd (integral_expansion μ hpq hw hh hT)
    (expected_spend μ hpq hh hT π hρ hs)
  intro e _
  exact mul_nonneg (Real.rpow_nonneg (hh e.1).le _) measureReal_nonneg

theorem priority_bound (hq : 1 < q) (hw : ∀ i, 0 < w i) (hh : ∀ i, 0 < h i)
    (hT : ∀ i, MeasurableSet (T i)) (hρ : ∀ a, 0 ≤ ρ a) (hs : ∑ a, ρ a = 1)
    (hπ : ∀ e ∈ edges ι, 0 < event ρ π e) (hd : 0 < sSup (costs μ q h T)) :
    let p := q/(q-1)
    (objective μ p q w h T / sSup (costs μ q h T))^((q-1)⁻¹) ≤
      ∑ e ∈ edges ι, |coefficient q w h e|^p / (event ρ π e)^(p-1) :=
  conjugate_bound (Real.HolderConjugate.conjExponent hq).symm hw hh hT hρ hs hπ hd

end ThreeIndicators.Priority
