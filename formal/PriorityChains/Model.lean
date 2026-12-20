import PriorityChains.Budget
import Mathlib.Data.Real.Sqrt

/-! The order-two ratio on the original measurable test model. -/

noncomputable section
namespace PriorityChains
open Finset MeasureTheory ThreeIndicators.Priority

def kernel (x : ℝ) := 1/Real.sqrt x

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
variable {μ : Measure Ω} {T : ι → Set Ω} {h w : ι → ℝ}

def numeratorRoot (μ : Measure Ω) (T : ι → Set Ω) (h : ι → ℝ) :=
  ∫ ω, Real.sqrt (∑ i, (T i).indicator (fun _ => h i) ω) ∂μ

theorem mass_root (μ : Measure Ω) (T : ι → Set Ω) (h : ι → ℝ) :
    mass μ T h univ kernel = numeratorRoot μ T h := by
  classical
  have he (ω : Ω) : total h (active T ω) = ∑ i, (T i).indicator (fun _ => h i) ω := by
    rw [total,active,sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases hi : ω ∈ T i <;> simp [hi]
  have hp : integrand T h univ kernel =
      (fun ω => Real.sqrt (∑ i, (T i).indicator (fun _ => h i) ω)) := by
    funext ω
    rw [integrand,contribution,if_pos (subset_univ _),kernel,← mul_div_assoc,mul_one,
      Real.div_sqrt,he]
  rw [mass,hp,numeratorRoot]

theorem from_budget {a b d : ℝ} (hd : 0 < d)
    (h : ∀ s, 2*s*a ≤ b+s^2*d) : a^2/d ≤ b := by
  have hk := h (a/d)
  field_simp at hk
  rw [div_le_iff₀ hd]
  linarith only [hk]

theorem measurable_bound [IsFiniteMeasure μ] (hh : ∀ i, 0 < h i) (hw : ∀ i, 0 < w i)
    (hT : ∀ i, MeasurableSet (T i)) (hd : 0 < sSup (costs μ 2 h T)) :
    (numeratorRoot μ T h)^2 / sSup (costs μ 2 h T) ≤
      bound h w (Fintype.card ι) univ kernel := by
  rw [← mass_root,← card_univ]
  exact from_budget hd (recursive_budget hh hw hT univ (root_charges hh) kernel)

theorem three_quarter_bound [IsFiniteMeasure μ] (hh : ∀ i, 0 < h i)
    (hT : ∀ i, MeasurableSet (T i)) (hd : 0 < sSup (costs μ 2 h T)) :
    (numeratorRoot μ T h)^2 / sSup (costs μ 2 h T) ≤
      bound h (fun i => (h i)^((3:ℝ)/4)) (Fintype.card ι) univ kernel :=
  measurable_bound hh (fun i => Real.rpow_pos_of_pos (hh i) _) hT hd

end PriorityChains
