import CutOverlaps.OddsMean

/-! The entropy and the cost of a forecast are both
sums over the two parts of each conditioning cell. -/

noncomputable section
open MeasureTheory Set
namespace CutOverlaps.Dictionary.Odds
open Cells Narrow

variable {Ω : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Finite Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ]

theorem two_pieces (C A : Set Ω) {f : Ω → ℝ} {s t : ℝ}
    (yes : ∀ x ∈ C, x ∈ A → f x = s) (no : ∀ x ∈ C, x ∉ A → f x = t) :
    (∫ x in C, f x ∂μ) = μ.real (C ∩ A)*s + μ.real (C ∩ Aᶜ)*t := by
  have same : (C ∩ A) ∪ (C ∩ Aᶜ) = C := by ext; simp
  have disj : Disjoint (C ∩ A) (C ∩ Aᶜ) :=
    disjoint_left.mpr fun _ h g => g.2 h.2
  have h := setIntegral_union disj (Set.toFinite _).measurableSet
    (Integrable.of_finite (μ := μ) (f := f)).integrableOn
    (Integrable.of_finite (μ := μ) (f := f)).integrableOn
  rw [same] at h
  have l : EqOn f (fun _ => s) (C ∩ A) := fun _ hx => yes _ hx.1 hx.2
  have r : EqOn f (fun _ => t) (C ∩ Aᶜ) := fun _ hx => no _ hx.1 hx.2
  rw [h,setIntegral_congr_fun (Set.toFinite _).measurableSet l,
    setIntegral_congr_fun (Set.toFinite _).measurableSet r,
    setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul]

theorem one_row (C A : Set Ω) (Y : Cells Ω) {B : Set Ω} (part : B ∈ Y.parts) :
    (∫ x in C ∩ B, score μ C (test A) Y x ∂μ) =
      μ.real ((C ∩ B) ∩ A) * (bits (μ.real ((C ∩ B) ∩ A)) - bits (μ.real (C ∩ B))) +
      μ.real ((C ∩ B) ∩ Aᶜ) * (bits (μ.real ((C ∩ B) ∩ Aᶜ)) - bits (μ.real (C ∩ B))) := by
  refine two_pieces μ (C ∩ B) A ?_ ?_
  · intro x hx yes
    simp only [score,pointCost,pair,test,flag,if_pos yes,Y.eq_of_mem part hx.2,inter_assoc]
  intro x hx no
  simp only [score,pointCost,pair,test,flag,if_neg no,Y.eq_of_mem part hx.2,inter_assoc]

theorem totals (C A : Set Ω) :
    μ.real C = μ.real (C ∩ A) + μ.real (C ∩ Aᶜ) := by
  have same : (C ∩ A) ∪ (C ∩ Aᶜ) = C := by ext; simp
  have disj : Disjoint (C ∩ A) (C ∩ Aᶜ) :=
    disjoint_left.mpr fun _ h g => g.2 h.2
  rw [←measureReal_union disj (Set.toFinite _).measurableSet,same]

end CutOverlaps.Dictionary.Odds
